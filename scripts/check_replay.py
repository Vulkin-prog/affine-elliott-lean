#!/usr/bin/env python3
"""Check the compared sources and optionally reproduce or hash Lean exports.

Run after lake build ElliottChallenge ElliottSolution. Reading import headers
uses Lean itself. The source fingerprint includes project modules only.
No privilege or system parameter changes and no registry interaction.
"""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
KIND = ("Solution", "Challenge")
IMPORTS = r"""import Lean
open Lean

partial def visit (n : Name) : StateT (Std.HashSet Name) IO Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let file ← findOLean n
  let (data, _) ← readModuleData file
  IO.println s!"{n}\t{file}"
  for i in data.imports do
    visit i.module

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for name in args do
    discard <| (visit name.toName).run {}
"""


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    h = sha256()
    with path.open("rb") as f:
        while data := f.read(8 << 20):
            h.update(data)
    return h.hexdigest()


def sources(rows):
    sources = {}
    modules = {}
    build = (ROOT / ".lake/build/lib/lean").resolve()
    for row in rows:
        name, f = row.split("\t")
        require(name not in modules, "Duplicate module " + name)
        obj = Path(f).absolute()
        modules[name] = obj
        if obj.is_relative_to(build):
            filename = name.replace(".", "/") + ".lean"
            require(build / (filename[:-4] + "olean") == obj, name + " has unexpected path")
            sources[filename] = digest(ROOT / filename)
    body = "".join(f"{h}  {k}\n" for k, h in sorted(sources.items()))
    return {"modules": len(modules), "local_modules": len(sources),
            "source_tree_sha256": sha256(body.encode()).hexdigest()}, modules


def lean_tree(root):
    """Hash every repository Lean source, independently of the Lake cache."""
    files = {}
    for base, dirs, names in os.walk(root):
        dirs[:] = [name for name in dirs if name not in {".git", ".lake"}]
        for name in dirs:
            directory = Path(base) / name
            require(not directory.is_symlink(), "Directory link: " + str(directory))
        for name in names:
            if name.endswith(".lean"):
                path = Path(base) / name
                require(path.is_file() and not path.is_symlink(), "Invalid source: " + str(path))
                files[path.relative_to(root).as_posix()] = digest(path)
    body = "".join(f"{h}  {k}\n" for k, h in sorted(files.items()))
    return {"files": len(files), "source_tree_sha256": sha256(body.encode()).hexdigest()}


def check_records(config, record):
    for path, expected in record["inputs"].items():
        require(digest(ROOT / path) == expected, "Changed " + path)
    tree = lean_tree(ROOT)
    require(tree == record["lean_tree"], "Changed Lean source list or contents")
    print(tree["files"], "Lean sources match the recorded tree")
    isolated = json.loads((ROOT / "docs/isolated-challenge.json").read_text())
    targets = record["export_targets"]
    require(len(targets) == len(set(targets)) == isolated["export_targets"] and
            set(config["theorem_names"]) <= set(targets), "Unexpected target set")
    for k in KIND:
        item = record["inventory"][k]
        info = record["exports"][k]
        axioms = config["permitted_axioms"] + (["sorryAx"] if k == "Challenge" else [])
        require(item["requested"] == item["present"] == len(targets) and
                item["theorems"] == len(config["theorem_names"]), "Target count: " + k)
        require(item["axioms"] == sorted(axioms), "Axiom inventory: " + k)
        require(item["sha256"] == info["out_sha256"] and item["bytes"] == info["out_bytes"]
                and info["exit"] == 0, "Export record: " + k)
    item = record["inventory"]["Challenge"]
    require(item["sha256"] == isolated["export_sha256"] and
            item["bytes"] == isolated["export_bytes"] and
            record["closure"]["Challenge"]["modules"] == isolated["source_count"],
            "The two builds of the specification differ")


def check_sources(config, record):
    modules = {}
    names = [config[k.lower() + "_module"] for k in KIND]
    with TemporaryDirectory() as d:
        p = Path(d) / "Imports.lean"
        p.write_text(IMPORTS, encoding="utf8")
        rows = subprocess.check_output(
            ["lake", "env", "lean", "--run", str(p), *names], cwd=ROOT,
            text=True).splitlines()
    boundary = next(i for i, row in enumerate(rows) if row.startswith(names[1] + "\t"))
    for k, segment in zip(KIND, (rows[:boundary], rows[boundary:])):
        result, modules[k] = sources(segment)
        require(names[1] not in modules[k] or k == "Challenge", "Challenge in Solution")
        require(result == record["closure"][k], f"{k} import or source change {result}")
        print(k, "verified", result)
    return modules


def compact_tree(directory, modules):
    """Only affect the exporter's search for project and Mathlib objects."""
    for name, obj in modules.items():
        if name.split(".")[0] != "Mathlib" and not obj.is_relative_to(
                (ROOT / ".lake/build/lib/lean").resolve()):
            continue
        dest = directory / (name.replace(".", "/") + ".olean")
        dest.parent.mkdir(exist_ok=True, parents=True)
        for suffix in ("", ".private", ".server"):
            src = Path(str(obj) + suffix)
            if src.exists():
                Path(str(dest) + suffix).symlink_to(src)


def export(folder, config, record, modules, compact):
    folder.mkdir(exist_ok=True, parents=True)
    targets = record["export_targets"]
    require(set(config["theorem_names"]) <= set(targets), "Missing comparison targets")
    path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
    for k in reversed(KIND):
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=path)
        target = folder / (k + ".jsonl")
        with TemporaryDirectory() as d, target.open("xb") as output:
            if k == "Solution" and compact:
                compact_tree(Path(d), modules[k])
                env["LEAN_PATH"] = d + os.pathsep + path
            subprocess.run(["leanexport", config[k.lower() + "_module"], "--", *targets],
                           cwd=ROOT, stdout=output, check=True, env=env)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--hash", type=Path, metavar="FOLDER",
                        help="Compare both existing exports to the recorded bytes")
    parser.add_argument("--export", type=Path, metavar="FOLDER",
                        help="Generate two NEW uncompressed JSONL exports")
    parser.add_argument("--compact", action="store_true",
                        help="Omit optional IR in the Solution search path while exporting")
    parser.add_argument("--records-only", action="store_true",
                        help="Check recorded sources and reports without running Lean or Lake")
    parser.add_argument("--exports-only", action="store_true",
                        help="Inspect the exports without asserting a comparator verdict")
    args = parser.parse_args()
    require(not args.records_only or not (args.export or args.hash),
            "--records-only excludes --export and --hash")
    require(not args.compact or args.export, "--compact requires --export")
    config = json.loads((ROOT / "comparator.json").read_text())
    evidence = json.loads((ROOT / "docs/comparison.json").read_text())
    if args.exports_only:
        print("Checking exports only. This does not certify the comparator verdict.")
    else:
        require((ROOT / "docs/comparator-report.json").is_file(),
                "No local comparator verdict recorded. To inspect the exports, use --exports-only.")
        report = json.loads((ROOT / "docs/comparator-report.json").read_text())
        require(report["judgement"] == "accepted" and report["sandboxed"], "Comparator failure")
        detail = report["report"]
        actual = {key: detail["config"][key] for key in config}
        require(actual == config and not detail["config"]["definition_names"], "Comparison drift")
        for check in ("compare_statements", "check_axioms"):
            require(detail[check]["judgement"] == "success", "Failed " + check)
        require(detail["kernel_reports"]["Lean default"]["judgement"] == "success", "Kernel failed")
    check_records(config, evidence)
    if args.records_only:
        return
    modules = check_sources(config, evidence)
    if args.export:
        export(args.export.resolve(), config, evidence, modules, args.compact)
    if args.hash:
        for k in KIND:
            path = args.hash / (k + ".jsonl")
            entry = evidence["exports"][k]
            require(path.stat().st_size == entry["out_bytes"] and
                    digest(path) == entry["out_sha256"], "Different export " + k)
            print(k, "export digest verified")


if __name__ == "__main__":
    main()
