#!/usr/bin/env python3
"""Run pinned official JSON Schema Test Suite (Draft 2020-12) cases against
the schemafits CLI (`{"const": instance} -> schema`).

Every valid instance must yield `compatible` (exit 0) or `unknown` (exit 2).
Every invalid instance must yield `incompatible` (exit 1) or `unknown` (exit 2).
Any wrong verdict (`failed > 0`) or unexpected parse error (`errors > 0`) fails
the check.
"""

import collections
import json
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
SUITE_DIR = ROOT / "tests" / "official-suite" / "tests"
REV_FILE = ROOT / "tests" / "official-suite" / "REVISION"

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
    failures = []
    per_file = collections.defaultdict(lambda: [0, 0, 0, 0])

    with tempfile.TemporaryDirectory() as tmp:
        old_p = pathlib.Path(tmp) / "old.json"
        new_p = pathlib.Path(tmp) / "new.json"
        for f in sorted(SUITE_DIR.glob("*.json")):
            doc = json.loads(f.read_text())
            if not compat_2020(doc.get("compatibility")):
                continue
            for group in doc.get("tests", []):
                if not compat_2020(group.get("compatibility")):
                    continue
                new_p.write_text(json.dumps(group["schema"]))
                for t in group.get("tests", []):
                    if not compat_2020(t.get("compatibility")):
                        continue
                    old_p.write_text(json.dumps({"const": t["data"]}))
                    r = subprocess.run(
                        [binary, "check", "--json", str(old_p), str(new_p)],
                        capture_output=True,
                        text=True,
                    )
                    rc = r.returncode
                    if rc == 2:
                        out = json.loads(r.stdout)
                        if "unsupported" in out:
                            unk_unsup += 1
                            per_file[f.name][1] += 1
                        else:
                            unk_subs += 1
                            per_file[f.name][2] += 1
                    elif rc == 3:
                        errors += 1
                        per_file[f.name][3] += 1
                        failures.append(
                            (f.name, group["description"], t["description"], t["valid"], "error", r.stdout.strip() or r.stderr.strip())
                        )
                    elif (t["valid"] and rc == 0) or ((not t["valid"]) and rc == 1):
                        passed += 1
                        per_file[f.name][0] += 1
                    else:
                        failed += 1
                        per_file[f.name][3] += 1
                        failures.append(
                            (f.name, group["description"], t["description"], t["valid"], f"rc={rc}", r.stdout.strip())
                        )

    total = passed + unk_unsup + unk_subs + failed + errors
    print(f"Official JSON Schema Test Suite (Draft 2020-12, pinned {suite_rev[:12]}):")
    print(
        f"  total={total} passed={passed} unknown_unsupported={unk_unsup} "
        f"unknown_subsumption={unk_subs} failed={failed} errors={errors}"
    )
    if failures:
        for item in failures[:25]:
            print("  FAIL:", item, file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
