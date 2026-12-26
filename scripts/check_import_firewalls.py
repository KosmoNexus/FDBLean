#!/usr/bin/env python3
"""Import-graph firewalls, checked from the source files.

1. `FDBLean.Traits` and `FDBLean.Involutions` import nothing but the
   alphabet, so the trait tables and the relation tables cannot be defined
   from one another.
2. Nothing reachable from `FDBLean.Flagship` or `FDBLean.FlagshipAxiomAudit`
   is one of the translation-table modules, so no codon-to-amino-acid table
   can enter a numbered result.
3. No `FDBLean` module imports `KTBridge` or `FDBRibosome`.
4. No `FDBRibosome` module imports anything outside `FDBRibosome`.

Exit status 0 means every firewall holds.

Usage:  python3 scripts/check_import_firewalls.py [repository root]
"""
import pathlib
import re
import sys

IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+(\S+)", re.M)
TRANSLATION = {"FDBLean.AminoAcid", "FDBLean.StandardCode", "FDBLean.Charge",
               "FDBLean.PositionalChargeLaw", "FDBLean.MainTheoremChain"}
LOCAL = ("FDBLean", "KTBridge", "FDBRibosome")


def imports(root: pathlib.Path, module: str) -> list[str]:
    path = root / (module.replace(".", "/") + ".lean")
    return IMPORT.findall(path.read_text(encoding="utf-8")) if path.exists() else []


def closure(root: pathlib.Path, module: str) -> set[str]:
    seen, stack = set(), [module]
    while stack:
        m = stack.pop()
        if m in seen or not m.startswith(LOCAL):
            continue
        seen.add(m)
        stack.extend(imports(root, m))
    return seen


def main() -> int:
    root = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(".")
    problems = []

    for module in ("FDBLean.Traits", "FDBLean.Involutions"):
        direct = imports(root, module)
        if direct != ["FDBLean.Base"]:
            problems.append(f"{module} imports {direct}, expected only FDBLean.Base")

    for module in ("FDBLean.Flagship", "FDBLean.FlagshipAxiomAudit"):
        leaked = closure(root, module) & TRANSLATION
        if leaked:
            problems.append(f"{module} reaches {sorted(leaked)}")

    for path in sorted((root / "FDBLean").glob("*.lean")):
        for imported in IMPORT.findall(path.read_text(encoding="utf-8")):
            if imported.startswith(("KTBridge", "FDBRibosome")):
                problems.append(f"{path} imports {imported}")

    for path in sorted((root / "FDBRibosome").glob("*.lean")):
        for imported in IMPORT.findall(path.read_text(encoding="utf-8")):
            if not imported.startswith("FDBRibosome."):
                problems.append(f"{path} imports {imported}")

    for problem in problems:
        print(problem)
    reach = closure(root, "FDBLean.Flagship")
    print(f"FDBLean.Flagship reaches {len(reach)} local modules; {len(problems)} firewall violations")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
