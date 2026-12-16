#!/usr/bin/env python3
"""Rebuild the statement file alone and check its full source closure.

Requires a trusted checkout, the pinned toolchain with Lean sources and
the nine packages with their Git histories and built objects. No project
Lake build or locally built solution modules are used. This portable check
does not provide OS confinement. See docs/comparison.md for the separate
Bubblewrap run and for the difference between source and proof checks.
"""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
from check_replay import ROOT, IMPORTS, digest, require


def load(name):
    return json.loads((ROOT / name).read_text(encoding="utf-8"))


def revision(package):
    return subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=package, text=True
    ).strip()


def tracked(package, commit):
    """Return the Git object IDs of Lean sources in a pinned upstream tree."""
    tree = subprocess.check_output(
        ["git", "ls-tree", "-r", "-z", commit], cwd=package
    )
    result = {}
    for entry in tree.split(b"\0"):
        if entry.endswith(b".lean"):
            attrs, name = entry.split(b"\t", 1)
            result[name.decode()] = attrs.split()[2].decode()
    return result


def module_source(module, obj, statement, output, prefix, packages, trees):
    """Resolve a compiled import to its source, rejecting local helpers."""
    require(obj.is_absolute() and obj.resolve() == obj and obj.is_file(),
            "Unexpected object path " + str(obj))
    rel = module.replace(".", "/") + ".lean"
    if obj.is_relative_to(output):
        require(module == statement.stem, "Extra local module " + module)
        return "Challenge", statement
    if obj.is_relative_to(prefix / "lib/lean"):
        base = prefix / "src/lean"
        file = base / rel
        if not file.is_file() and module.startswith("Lake"):
            file = base / "lake" / rel
        return "Lean", file
    matches = [n for n, path in packages.items()
               if obj.is_relative_to(path / ".lake/build/lib/lean")]
    require(len(matches) == 1, "Unknown origin for " + module)
    key = matches[0]
    file = packages[key] / rel
    require(file.is_file() and file.resolve() == file, "Missing or redirected " + rel)
    body = file.read_bytes()
    oid = sha1(f"blob {len(body)}\0".encode() + body).hexdigest()
    require(oid == trees[key].get(rel), "Upstream source changed " + rel)
    return key, file


def inspect(args):
    proof = load("docs/isolated-challenge.json")
    for file, h in proof["inputs"].items():
        require(digest(ROOT / file) == h, "Changed " + file)
    config = load("comparator.json")
    name = config["challenge_module"]
    targets = load("docs/comparison.json")["export_targets"]
    require(set(config["theorem_names"]) <= set(targets) and
            len(targets) == proof["export_targets"] == len(set(targets)),
            "Different export targets")
    prefix = Path(subprocess.check_output(
        ["lean", "--print-prefix"], cwd=ROOT, text=True).strip()).resolve()
    version = subprocess.check_output(
        [prefix / "bin/lean", "--version"], cwd=ROOT, text=True)
    require(version.startswith("Lean (version 4.37.0,"), "Wrong Lean version")
    pins = {p["name"]: p["rev"] for p in load("lake-manifest.json")["packages"]}
    require(pins == proof["versions"], "Dependency pins changed")
    packages = {n: (ROOT / ".lake/packages" / n).resolve() for n in pins}
    for key, package in packages.items():
        require(revision(package) == pins[key], "Wrong revision of " + key)
    trees = {n: tracked(path, pins[n]) for n, path in packages.items()}
    paths = [prefix / "lib/lean", *(p / ".lake/build/lib/lean" for p in packages.values())]
    base = {"PATH": os.pathsep.join([str(prefix / "bin"), os.defpath]),
            "LANG": "C.UTF-8", "LEAN_NUM_THREADS": "1"}
    with TemporaryDirectory() as tmp:
        temp = Path(tmp).resolve()
        source = temp / "source"
        output = temp / "output"
        source.mkdir()
        output.mkdir()
        statement = source / (name + ".lean")
        shutil.copyfile(ROOT / statement.name, statement)
        base.update(HOME=str(temp), TMPDIR=str(temp),
                    LEAN_PATH=os.pathsep.join(map(str, paths)),
                    LEAN_SRC_PATH=os.pathsep.join(map(str, [
                        source, *packages.values(), prefix / "src/lean",
                        prefix / "src/lean/lake"])))
        lean = prefix / "bin/lean"
        obj = output / (name + ".olean")
        subprocess.run([lean, "-j1", "-o", obj, statement],
                       cwd=source, env=base, check=True, stdout=subprocess.DEVNULL)
        inspector = source / "ReadImports.lean"
        inspector.write_text(IMPORTS, encoding="utf-8")
        base["LEAN_PATH"] = str(output) + os.pathsep + base["LEAN_PATH"]
        raw = subprocess.check_output([lean, "-j1", "--run", inspector, name],
                                      cwd=source, env=base, text=True)
        counts = Counter()
        files = {}
        for line in raw.splitlines():
            module, path = line.split("\t")
            key, file = module_source(module, Path(path), statement, output,
                                      prefix, packages, trees)
            counts[key] += 1
            files[key + "/" + module.replace(".", "/") + ".lean"] = digest(file)
        require(counts["Challenge"] == 1 and counts == proof["sources_by_package"]
                and len(files) == proof["source_count"], "Import closure changed")
        body = "".join(f"{h}  {k}\n" for k, h in sorted(files.items()))
        require(sha256(body.encode()).hexdigest() == proof["source_tree_sha256"],
                "Different transitive sources")
        print("Verified", len(files), "sources, including one project file")
        if args.export or args.hash:
            path = args.export or temp / "Challenge.jsonl"
            with path.open("xb") as out:
                subprocess.run([prefix / "bin/leanexport", name, "--", *targets],
                               env=base, cwd=source, check=True, stdout=out)
            print(path.name, path.stat().st_size, digest(path))
            if args.hash:
                require(digest(path) == proof["export_sha256"], "Different export bytes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, help="Write a new Challenge JSONL file")
    parser.add_argument("--hash", action="store_true", help="Compare export bytes too")
    inspect(parser.parse_args())
