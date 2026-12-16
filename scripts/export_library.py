#!/usr/bin/env python3
"""Write one additional, non-registry Lean export of both audit inventories."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
from check_replay import ROOT, IMPORTS, compact_tree, require, sources

MODULES = ["AffineElliott", "ElliottSolution", "ElliottUnconditional", "ElliottExtensions"]


def load(filename):
    return json.loads((ROOT / "docs" / filename).read_text())


def targets():
    library = load("library-axioms.json")
    specializations = load("registration-axioms.json")["axioms"]
    require(not set(library).intersection(specializations), "Duplicate audit name")
    names = list(load("comparison.json")["export_targets"])
    return list(dict.fromkeys(names + sorted(library) + sorted(specializations)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--names", action="store_true", help="Print only the target list")
    parser.add_argument("--compact", action="store_true", help="Minimize optional IR mappings")
    args = parser.parse_args()
    names = targets()
    if args.names:
        print(*names, sep="\n")
        return
    path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
    with TemporaryDirectory() as d:
        if args.compact:
            p = Path(d) / "Imports.lean"
            src = IMPORTS.split("  for name in args do")[0]
            src += "  discard <| (args.forM fun name => visit name.toName).run {}\n"
            p.write_text(src, encoding="utf8")
            rows = subprocess.check_output(
                ["lake", "env", "lean", "--run", str(p), *MODULES], cwd=ROOT,
                text=True).splitlines()
            summary, modules = sources(rows)
            require("ElliottChallenge" not in modules, "Challenge imported in proofs")
            print(summary, file=sys.stderr, flush=True)
            compact_tree(Path(d), modules)
            path = d + os.pathsep + path
        print(len(names), "targets including primitives", file=sys.stderr, flush=True)
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=path)
        subprocess.run(["leanexport", *MODULES, "--", *names], cwd=ROOT, env=env, check=True)


if __name__ == "__main__":
    main()
