"""Exercise the native gate and the composite action's runner contract."""
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

from jsonschema import Draft202012Validator

root = Path(__file__).resolve().parents[1]
binary = Path(sys.argv[1]).resolve()
examples = root / "examples"
old = examples / "user-v1.json"
wide = examples / "user-v2-widened.json"
narrow = examples / "user-v2-required-email.json"


def gate(code, *args, mode="gate"):
    proc = subprocess.run([binary, mode, "--json", *args], capture_output=True, timeout=15)
    assert proc.returncode == code, proc
    assert not proc.stderr, proc.stderr
    report = json.loads(proc.stdout)
    assert report["result"] == ["compatible", "incompatible", "unknown", "error"][code]
    return report


def action(tmp, new, code, decoder=""):
    outputs = tmp / "outputs"
    summary = tmp / "summary"
    outputs.write_text("")
    summary.write_text("")
    env = dict(os.environ, GITHUB_OUTPUT=str(outputs), GITHUB_STEP_SUMMARY=str(summary),
               OLD_SCHEMA=str(old), NEW_SCHEMA=str(new), RUNNER_TEMP=str(tmp),
               LEANPACT=str(binary), VERIFY_CMD=decoder)
    proc = subprocess.run([sys.executable, "-I", root / "actions/schema-gate/gate.py"],
                          env=env, timeout=15, capture_output=True)
    assert proc.returncode == code, proc
    result = ["compatible", "incompatible", "unknown", "error"][code]
    text = outputs.read_text()
    assert text.startswith(f"result={result}\nsummary<<END\n{summary.read_text()}END\n")
    assert f"| {result} |" in summary.read_text()
    if "report=" in text:
        return json.loads(Path(text.split("report=")[1].strip()).read_text())


with tempfile.TemporaryDirectory() as directory:
    tmp = Path(directory)
    marker = tmp / "called"
    os.environ["MARKER"] = str(marker)
    record = 'cat > "$MARKER"; echo noise; echo noise >&2'
    for code, new in [(0, wide), (2, examples / "unsupported-regex.json"),
                      (3, examples / "invalid.json")]:
        report = gate(code, "--verify-cmd", record, old, new)
        assert "decoder" not in report and "counterexample" not in report
        assert action(tmp, new, code, record) is None
        assert not marker.exists()

    witness = gate(1, old, narrow)["counterexample"]
    assert Draft202012Validator(json.loads(old.read_text())).is_valid(witness)
    assert not Draft202012Validator(json.loads(narrow.read_text())).is_valid(witness)
    decode = shlex.join([sys.executable, "-I", str(examples / "decode_new.py")])
    rejected = gate(1, old, narrow, "--verify-cmd", decode)
    assert rejected["decoder"] == {"result": "rejected", "exitCode": 1}
    assert action(tmp, narrow, 1, decode) == rejected
    accepted = gate(1, "--verify-cmd", record, "--", old, narrow)
    assert accepted["decoder"] == {"result": "accepted", "exitCode": 0}
    assert json.loads(marker.read_text()) == witness
    failed = gate(3, "--verify-cmd", "cat >/dev/null; exit 42", old, narrow)
    assert failed["decoder"] == {"result": "error", "exitCode": 42}
    assert failed["counterexample"] == witness
    assert action(tmp, narrow, 3, "cat >/dev/null; exit 42") == failed

    for flags in [[], [""], ["cat", "--verify-cmd", "cat"]]:
        gate(3, old, narrow, "--verify-cmd", *flags)
    gate(3, old, narrow, "--verify-cmd", record, mode="check")

    # A null witness is distinct from a missing witness. Strings are data even
    # when their contents look like shell expansions.
    schema = tmp / "old schema.json"
    never = tmp / "never.json"
    never.write_text("false")
    for value in [None, '$(echo unexpected) "quoted"\n']:
        schema.write_text(json.dumps({"const": value}))
        gate(1, schema, never, "--verify-cmd", record)
        assert json.loads(marker.read_text()) == value

print("gate and composite action fixtures passed")
