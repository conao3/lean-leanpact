"""Run the native gate and publish its result before propagating failure."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    env = os.environ
    args = [env["LEANPACT"], "gate", "--json"]
    if env["VERIFY_CMD"]:
        args.extend(["--verify-cmd", env["VERIFY_CMD"]])
    args.extend(["--", env["OLD_SCHEMA"], env["NEW_SCHEMA"]])
    try:
        proc = subprocess.run(args, stdout=subprocess.PIPE)
        # Keep the original bytes for the artifact, including exact decimals.
        report = json.loads(proc.stdout, parse_int=str, parse_float=str)
        result = report["result"]
        if proc.returncode != ["compatible", "incompatible", "unknown", "error"].index(result):
            raise ValueError("unexpected gate exit status")
    except (OSError, ValueError, KeyError, TypeError) as exc:
        print(f"Cannot run leanpact gate: {exc}", file=sys.stderr)
        result, report = "error", {}

    decoder = report.get("decoder", {}).get("result", "skipped")
    witness = "counterexample" in report
    summary = (
        "### Leanpact schema gate\n\n"
        "| Result | Decoder | Counterexample |\n"
        "| --- | --- | --- |\n"
        f"| {result} | {decoder} | {'attached' if witness else 'none'} |\n"
    )
    with open(env["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as job:
        job.write(summary)
    with open(env["GITHUB_OUTPUT"], "a", encoding="utf-8") as outputs:
        print(f"result={result}", file=outputs)
        print(f"summary<<END\n{summary}END", file=outputs)
        if witness:
            directory = tempfile.mkdtemp(dir=env["RUNNER_TEMP"])
            path = Path(directory) / "counterexample.json"
            path.write_bytes(proc.stdout)
            print(f"report={path}", file=outputs)
    if result in ("error", "unknown") and report:
        print(json.dumps(report["message"]), file=sys.stderr)
    return proc.returncode if report else 3


if __name__ == "__main__":
    sys.exit(main())
