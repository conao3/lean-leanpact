#!/usr/bin/env python3
"""Verify that every non-private Lean theorem is listed in Audit.lean."""

from __future__ import annotations

import pathlib
import re
import sys

MODIFIERS = {"private", "protected", "noncomputable", "scoped", "local", "partial", "unsafe"}


def strip_comments(text: str) -> str:
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        if depth == 0:
            if in_str:
                out.append(ch)
                if ch == "\\" and i + 1 < n:
                    out.append(text[i + 1])
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
                i += 1
                continue
            if ch == '"':
                in_str = True
                out.append(ch)
                i += 1
                continue
            if text.startswith("/-", i):
                depth = 1
                out.append("  ")
                i += 2
                continue
            if text.startswith("--", i):
                while i < n and text[i] != "\n":
                    i += 1
                continue
            out.append(ch)
            i += 1
        else:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
    return "".join(out)


def strip_leading_attrs_and_mods(s: str) -> tuple[set[str], str]:
    mods: set[str] = set()
    rest = s.lstrip()
    while rest:
        if rest.startswith("@["):
            depth = 1
            idx = 2
            while idx < len(rest) and depth > 0:
                if rest[idx] == "[":
                    depth += 1
                elif rest[idx] == "]":
                    depth -= 1
                idx += 1
            if depth != 0:
                break
            rest = rest[idx:].lstrip()
            continue
        m = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\b", rest)
        if m and m.group(1) in MODIFIERS:
            mods.add(m.group(1))
            rest = rest[m.end() :].lstrip()
            continue
        break
    return mods, rest


def collect_public_theorems(paths: list[pathlib.Path]) -> dict[str, str]:
    found: dict[str, str] = {}
    files: list[pathlib.Path] = []
    for p in paths:
        if p.is_dir():
            files.extend(sorted(p.rglob("*.lean")))
        elif p.is_file():
            files.append(p)

    for path in files:
        clean = strip_comments(path.read_text(encoding="utf-8"))
        ns_stack: list[str] = []
        scope_stack: list[tuple[str, str, int]] = []
        pending_mods: set[str] = set()

        for lineno, raw_line in enumerate(clean.splitlines(), 1):
            s = raw_line.strip()
            if not s:
                continue

            m_ns = re.match(r"^namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*$", s)
            if m_ns:
                parts = m_ns.group(1).split(".")
                ns_stack.extend(parts)
                scope_stack.append(("namespace", m_ns.group(1), len(parts)))
                pending_mods.clear()
                continue

            m_sec = re.match(r"^(section(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?|mutual)\s*$", s)
            if m_sec:
                scope_stack.append(("block", m_sec.group(2) or m_sec.group(1), 0))
                pending_mods.clear()
                continue

            m_end = re.match(r"^end(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$", s)
            if m_end and scope_stack:
                kind, _, count = scope_stack.pop()
                if kind == "namespace":
                    del ns_stack[len(ns_stack) - count :]
                pending_mods.clear()
                continue

            mods, rest = strip_leading_attrs_and_mods(s)
            if not rest:
                pending_mods |= mods
                continue

            all_mods = pending_mods | mods
            pending_mods = set()

            m_thm = re.match(r"^theorem(?:\s+|(?=[{(\[:]))([^\s{(\[:]+)", rest)
            if not m_thm:
                continue
            if "private" in all_mods:
                continue

            name = m_thm.group(1)
            if name.startswith("_root_."):
                fq = name[len("_root_.") :]
            elif ns_stack:
                fq = ".".join([*ns_stack, name])
            else:
                fq = name
            found[fq] = f"{path}:{lineno}"

    return found


def parse_audit(audit_path: pathlib.Path) -> tuple[list[str], list[str]]:
    clean = strip_comments(audit_path.read_text(encoding="utf-8"))
    listed: list[str] = []
    duplicates: list[str] = []
    seen: set[str] = set()
    for line in clean.splitlines():
        s = line.strip()
        if not s or s.startswith("import "):
            continue
        m = re.match(r"^#print\s+axioms\s+([^\s]+)\s*$", s)
        if m:
            name = m.group(1)
            if name in seen:
                duplicates.append(name)
            seen.add(name)
            listed.append(name)
    return listed, duplicates


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent.parent
    scan_targets = [
        root / "Leanpact.lean",
        root / "Leanpact",
        root / "Main.lean",
        root / "Tests.lean",
        root / "scripts" / "TestUnicode.lean",
    ]
    audit_path = root / "Audit.lean"

    theorems = collect_public_theorems(scan_targets)
    listed, duplicates = parse_audit(audit_path)
    listed_set = set(listed)
    thm_set = set(theorems)

    failed = False
    if duplicates:
        sys.stderr.write(
            "Duplicate #print axioms entries in Audit.lean:\n"
            + "\n".join(f"  {d}" for d in duplicates)
            + "\n"
        )
        failed = True

    missing = sorted(thm_set - listed_set)
    if missing:
        sys.stderr.write(
            "Unaudited public theorems (missing #print axioms in Audit.lean):\n"
            + "\n".join(f"  {name} ({theorems[name]})" for name in missing)
            + "\n"
        )
        failed = True

    extra = sorted(listed_set - thm_set)
    if extra:
        sys.stderr.write(
            "Unknown or private theorems listed in Audit.lean:\n"
            + "\n".join(f"  {name}" for name in extra)
            + "\n"
        )
        failed = True

    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
