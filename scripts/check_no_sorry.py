#!/usr/bin/env python3
"""Audit every .lean file in M1Lean for forbidden proof escapes:
sorry, admit, axiom, native_decide, trustCompiler, ofReduceBool, implemented_by, unsafe.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

FORBIDDEN = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"^\s*(?:private\s+|public\s+|protected\s+)?axiom\b", re.MULTILINE)),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("trustCompiler", re.compile(r"\btrustCompiler\b")),
    ("ofReduceBool", re.compile(r"\bofReduceBool\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("unsafe", re.compile(r"^\s*unsafe\b", re.MULTILINE)),
]
SKIP_DIRS = {".lake", ".git", "__pycache__", "build"}


def strip_lean_comments(text: str) -> str:
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            j = text.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            i += 1
    return "".join(out)


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    lean_files = sorted(
        p for p in root.rglob("*.lean")
        if p.is_file() and not any(part in SKIP_DIRS for part in p.relative_to(root).parts)
    )
    if not lean_files:
        sys.stderr.write("ERROR: No .lean files found!\n")
        return 1
    violations: list[tuple[str, str]] = []
    for path in lean_files:
        rel = path.relative_to(root).as_posix()
        cleaned = strip_lean_comments(path.read_text(encoding="utf-8"))
        for name, pat in FORBIDDEN:
            if pat.search(cleaned):
                violations.append((rel, name))
    if violations:
        for rel, name in violations:
            sys.stderr.write(f"FORBIDDEN [{name}] in {rel}\n")
        return 1
    print(
        f"check_no_sorry PASSED across {len(lean_files)} Lean files "
        "(0 sorry, 0 admit, 0 axiom, 0 native_decide, 0 trustCompiler, 0 ofReduceBool, 0 unsafe)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
