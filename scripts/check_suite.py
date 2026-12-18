#!/usr/bin/env python3
"""Run pinned official JSON Schema Test Suite (Draft 2020-12) cases against
the schemafits CLI in TWO independent modes:

1. Subsumption mode (`schemafits check --json {"const": instance} schema`):
   - Enforces exact suite size (1,190), `unknown_subsumption == 0`,
     minimum decisive count (>= 1,077), `failed == 0`, and `errors == 0`.
   - Validates returned JSON structure, exit status, and counterexample
     equality / rejection on every case.
2. Direct translator + validator mode (`schemafits validate --json schema instance`):
   - Runs directly against `JsonFront.parseSchema` + `JsonFront.parseJValP`
     + `SchemaFits.validate`, bypassing `subsumes` and `check`.
   - Distinguishes unsupported language features from incomplete subsumption
     by asserting that `check` and `validate` agree on every decisive case
     and have the exact same unsupported set.
"""

import collections
import decimal
import json
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
SUITE_DIR = ROOT / "tests" / "official-suite" / "tests"
REV_FILE = ROOT / "tests" / "official-suite" / "REVISION"

EXPECTED_TOTAL = 1190
MIN_DECISIVE = 1190
DRAFT_ORDER = {"3": 3, "4": 4, "6": 6, "7": 7, "2019": 2019, "2020": 2020, "next": 9999}


def compat_2020(expr):
    if not expr:
        return True
    for part in expr.split(","):
        part = part.strip()
        if part.startswith("<="):
            if 2020 > DRAFT_ORDER.get(part[2:], -1):
                return False
        elif part.startswith(">="):
            if 2020 < DRAFT_ORDER.get(part[2:], 99999):
                return False
        elif part.startswith("<"):
            if 2020 >= DRAFT_ORDER.get(part[1:], -1):
                return False
        elif part.startswith(">"):
            if 2020 <= DRAFT_ORDER.get(part[1:], 99999):
                return False
        elif part.startswith("="):
            if 2020 != DRAFT_ORDER.get(part[1:], -1):
                return False
        else:
            if 2020 < DRAFT_ORDER.get(part, 99999):
                return False
    return True


def json_schema_eq(a, b):
    """JSON Schema value equality (bool != int, exact decimal equality, key-order independent)."""
    if isinstance(a, bool) or isinstance(b, bool):
        return type(a) is type(b) and a == b
    if isinstance(a, (int, float, decimal.Decimal)) and isinstance(b, (int, float, decimal.Decimal)):
        return decimal.Decimal(str(a)) == decimal.Decimal(str(b))
    if type(a) is not type(b):
        return False
    if isinstance(a, list):
        return len(a) == len(b) and all(json_schema_eq(x, y) for x, y in zip(a, b))
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(json_schema_eq(a[k], b[k]) for k in a)
    return a == b


def main():
    if len(sys.argv) != 2:
        sys.exit("usage: check_suite.py <schemafits-binary>")
    binary = sys.argv[1]
    rev_lines = REV_FILE.read_text().strip().splitlines()
    suite_rev = rev_lines[1] if len(rev_lines) > 1 else "unknown"

    passed = 0
    unk_unsup = 0
    unk_subs = 0
    failed = 0
    errors = 0

    val_passed = 0
    val_unsup = 0
    val_failed = 0
    val_errors = 0
    check_vs_val_mismatches = 0

    failures = []
    unsup_by_file = collections.Counter()

    with tempfile.TemporaryDirectory() as tmp:
        old_p = pathlib.Path(tmp) / "old.json"
        new_p = pathlib.Path(tmp) / "new.json"
        inst_p = pathlib.Path(tmp) / "inst.json"
        reg_p = pathlib.Path(tmp) / "reg.json"
        for f in sorted(SUITE_DIR.glob("*.json")):
            doc = json.loads(f.read_text())
            if not compat_2020(doc.get("compatibility")):
                continue
            for group in doc.get("tests", []):
                if not compat_2020(group.get("compatibility")):
                    continue
                schema_text = json.dumps(group["schema"])
                new_p.write_text(schema_text)
                ext = group.get("externalSchemas")
                reg_args = []
                if ext:
                    reg_p.write_text(json.dumps(ext))
                    reg_args = ["--registry", str(reg_p)]
                for t in group.get("tests", []):
                    if not compat_2020(t.get("compatibility")):
                        continue
                    data = t["data"]
                    valid = t["valid"]
                    old_p.write_text(json.dumps({"const": data}))
                    inst_p.write_text(json.dumps(data))

                    # 1. Subsumption CLI check
                    r = subprocess.run(
                        [binary, "check", "--json", *reg_args, str(old_p), str(new_p)],
                        capture_output=True,
                        text=True,
                    )
                    rc = r.returncode
                    try:
                        out = json.loads(r.stdout, parse_float=decimal.Decimal, parse_int=decimal.Decimal)
                    except json.JSONDecodeError:
                        errors += 1
                        failures.append((f.name, group["description"], t["description"], "bad-json", r.stdout))
                        continue

                    if rc == 0:
                        if out.get("result") != "compatible" or "counterexample" in out or "unsupported" in out:
                            failed += 1
                            failures.append((f.name, group["description"], t["description"], "bad-json-0", out))
                        elif not valid:
                            failed += 1
                            failures.append((f.name, group["description"], t["description"], "false-compat", out))
                        else:
                            passed += 1
                    elif rc == 1:
                        if out.get("result") != "incompatible" or "counterexample" not in out:
                            failed += 1
                            failures.append((f.name, group["description"], t["description"], "bad-json-1", out))
                        elif valid:
                            failed += 1
                            failures.append((f.name, group["description"], t["description"], "false-incompat", out))
                        elif not json_schema_eq(out["counterexample"], data):
                            failed += 1
                            failures.append(
                                (f.name, group["description"], t["description"], "bad-ce", out["counterexample"], data)
                            )
                        else:
                            passed += 1
                    elif rc == 2:
                        if out.get("result") != "unknown":
                            failed += 1
                            failures.append((f.name, group["description"], t["description"], "bad-json-2", out))
                        elif "unsupported" in out:
                            unk_unsup += 1
                            unsup_by_file[f.name] += 1
                        else:
                            unk_subs += 1
                    elif rc == 3:
                        errors += 1
                        failures.append(
                            (f.name, group["description"], t["description"], valid, "error", r.stdout.strip() or r.stderr.strip())
                        )
                    else:
                        errors += 1
                        failures.append((f.name, group["description"], t["description"], f"rc={rc}", out))

                    # 2. Direct translator + executable validator check
                    rv = subprocess.run(
                        [binary, "validate", "--json", *reg_args, str(new_p), str(inst_p)],
                        capture_output=True,
                        text=True,
                    )
                    vrc = rv.returncode
                    if vrc == 2:
                        val_unsup += 1
                    elif vrc == 3:
                        val_errors += 1
                        failures.append((f.name, group["description"], t["description"], "val-error", rv.stdout))
                    elif (valid and vrc == 0) or ((not valid) and vrc == 1):
                        val_passed += 1
                    else:
                        val_failed += 1
                        failures.append((f.name, group["description"], t["description"], f"val-rc={vrc}", rv.stdout))

                    if rc != vrc:
                        check_vs_val_mismatches += 1
                        failures.append(
                            (f.name, group["description"], t["description"], f"check-vs-val:{rc}!={vrc}")
                        )

    total = passed + unk_unsup + unk_subs + failed + errors
    print(f"Official JSON Schema Test Suite (Draft 2020-12, pinned {suite_rev[:12]}):")
    print(
        f"  check   : total={total} passed={passed} unknown_unsupported={unk_unsup} "
        f"unknown_subsumption={unk_subs} failed={failed} errors={errors}"
    )
    print(
        f"  validate: total={val_passed + val_unsup + val_failed + val_errors} "
        f"passed={val_passed} unknown_unsupported={val_unsup} "
        f"failed={val_failed} errors={val_errors} mismatches={check_vs_val_mismatches}"
    )
    if unsup_by_file:
        breakdown = ", ".join(f"{k}={v}" for k, v in unsup_by_file.most_common())
        print(f"  unsupported by file: {breakdown}")

    if failures:
        for item in failures[:25]:
            print("  FAIL:", item, file=sys.stderr)
        sys.exit(1)
    if total != EXPECTED_TOTAL:
        sys.exit(f"suite size mismatch: got {total}, expected {EXPECTED_TOTAL}")
    if unk_subs != 0:
        sys.exit(f"expected unknown_subsumption == 0, got {unk_subs}")
    if passed < MIN_DECISIVE:
        sys.exit(f"decisive count regression: got {passed}, minimum {MIN_DECISIVE}")
    if check_vs_val_mismatches != 0:
        sys.exit(f"check vs direct validate mismatches: {check_vs_val_mismatches}")


if __name__ == "__main__":
    main()
