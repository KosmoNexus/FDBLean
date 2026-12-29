#!/usr/bin/env python3
"""Report source theorem declarations and the Flagship import closure.

This is a reproducible inventory, not a claim that every declaration is an
independent scientific result. Kernel verification is performed by lake build.
Comments and dependency-package sources are excluded.
"""

import argparse
import json
import pathlib
import re

from check_trust_rules import strip_comments


DECLARATION = re.compile(
    r"^\s*(?:(?:@\[[^\]]*\]|private|protected|noncomputable)\s+)*"
    r"(?:theorem|lemma)\s+([^\s:(]+)",
    re.MULTILINE,
)
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+(\S+)", re.MULTILINE)
TARGETS = ("FDBLean", "FDBRibosome", "KTBridge")


def inventory(root):
    modules = {}
    for target in TARGETS:
        paths = sorted((root / target).rglob("*.lean"))
        aggregate = root / f"{target}.lean"
        if aggregate.exists():
            paths.append(aggregate)
        for path in paths:
            module = ".".join(path.relative_to(root).with_suffix("").parts)
            code = strip_comments(path.read_text(encoding="utf-8"))
            modules[module] = {
                "path": path.relative_to(root).as_posix(),
                "target": target,
                "theorems": DECLARATION.findall(code),
                "imports": IMPORT.findall(code),
            }

    def closure(start):
        seen, todo = set(), [start]
        while todo:
            name = todo.pop()
            if name in seen or name not in modules:
                continue
            seen.add(name)
            todo.extend(modules[name]["imports"])
        return sorted(seen)

    def totals(names):
        return {
            "source_modules": len(names),
            "theorem_bearing_modules": sum(bool(modules[n]["theorems"]) for n in names),
            "theorem_declarations": sum(len(modules[n]["theorems"]) for n in names),
        }

    return {
        "counting_rule": "Named theorem/lemma declarations, comments excluded; no dependency sources.",
        "targets": {
            t: totals([n for n, m in modules.items() if m["target"] == t])
            for t in TARGETS
        },
        "flagship_closure": {
            **totals(closure("FDBLean.Flagship")),
            "modules": closure("FDBLean.Flagship"),
        },
        "modules": dict(sorted(modules.items())),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", nargs="?", type=pathlib.Path, default=pathlib.Path("."))
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    result = inventory(args.root)
    if args.json:
        print(json.dumps(result, indent=2, ensure_ascii=False))
    else:
        for name, info in result["targets"].items():
            print(f"{name}: {info['theorem_declarations']} theorem declarations; "
                  f"{info['theorem_bearing_modules']} theorem-bearing modules; "
                  f"{info['source_modules']} source modules including aggregate/audit files")
        info = result["flagship_closure"]
        print(f"Flagship import closure: {info['theorem_declarations']} theorem declarations "
              f"in {info['source_modules']} local modules")


if __name__ == "__main__":
    main()
