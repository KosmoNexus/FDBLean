#!/usr/bin/env python3
"""Text-level trust check for every Lean file in the repository.

Fails if `sorry`, `admit` or `native_decide` occurs anywhere outside a
comment, or if a top-level `axiom` is declared. Comments (line comments and
nested block comments, including docstrings) are removed first, so a file
may state the rule in prose.

This is a second line of defence. The first is the `#guard_msgs` axiom
gates inside the Lean sources, which the kernel enforces at build time.

Usage:  python3 scripts/check_trust_rules.py [repository root]
"""
import pathlib
import re
import sys

FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide)\b")
AXIOM = re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\b")


def strip_comments(text: str) -> str:
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        two = text[i:i + 2]
        if two == "/-":
            depth += 1
            i += 2
        elif two == "-/" and depth:
            depth -= 1
            i += 2
        elif depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif two == "--":
            while i < n and text[i] != "\n":
                i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def main() -> int:
    root = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(".")
    files = [f for f in sorted(root.glob("**/*.lean")) if ".lake" not in f.parts]
    problems = []
    for path in files:
        code = strip_comments(path.read_text(encoding="utf-8"))
        for number, line in enumerate(code.splitlines(), 1):
            found = FORBIDDEN.search(line)
            if found:
                problems.append(f"{path}:{number}: {found.group(1)}")
            if AXIOM.match(line):
                problems.append(f"{path}:{number}: axiom declaration")
    for problem in problems:
        print(problem)
    print(f"{len(files)} files scanned, {len(problems)} violations")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
