#!/usr/bin/env python3
"""Blindness check for the FDBRibosome target (Prohibition 17).

Every Lean file of the target must
  * import nothing outside the target itself, and
  * contain none of the anatomical or biochemical identifiers listed below.

The library's own name is removed before scanning, since it would otherwise
trip the check on every `namespace` line.

Exit status 0 means the target is blind. Any violation prints its file,
line number and reason, and the script exits with status 1.

Usage:  python3 scripts/check_prohibition17.py [repository root]
"""
import pathlib
import re
import sys

LIBRARY = "FDBRibosome"
CASE_SENSITIVE = ["A site", "P site", "E site", "tRNA", "GTP"]
CASE_INSENSITIVE = ["codon", "ribosome", "KTLean", "FDBLean", "Mathlib"]
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+(\S+)")


def scan(path: pathlib.Path) -> list[str]:
    problems = []
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        match = IMPORT.match(line)
        if match and not match.group(1).startswith(LIBRARY + "."):
            problems.append(f"{path}:{number}: imports {match.group(1)}")
        text = line.replace(LIBRARY, "")
        for word in CASE_SENSITIVE:
            if word in text:
                problems.append(f"{path}:{number}: contains '{word}'")
        lowered = text.lower()
        for word in CASE_INSENSITIVE:
            if word.lower() in lowered:
                problems.append(f"{path}:{number}: contains '{word}'")
    return problems


def main() -> int:
    root = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(".")
    files = sorted((root / LIBRARY).glob("**/*.lean")) + [root / f"{LIBRARY}.lean"]
    files = [f for f in files if f.exists()]
    if not files:
        print(f"no Lean files found under {root / LIBRARY}")
        return 1
    problems = [p for f in files for p in scan(f)]
    for problem in problems:
        print(problem)
    print(f"{len(files)} files scanned, {len(problems)} violations")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
