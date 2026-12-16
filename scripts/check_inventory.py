#!/usr/bin/env python3
"""Count the exported declaration groups and check the presence of every target.

Read lean4export v3.1.0 JSON Lines from standard input. This cross-check on the
uncompressed file supplements kernel replay. It does not typecheck proof terms.
"""
import argparse
from collections import Counter
import hashlib
import json
import sys

sys.dont_write_bytecode = True
from export_library import ROOT, load, targets


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


def inventory(stream, requested, theorems, challenge=False):
    names = [""]
    counts = Counter()
    kinds = {}
    axioms = []
    digest = hashlib.sha256()
    length = 0
    header = None

    def record(data, kind):
        name = names[data["name"]]
        if kind == "axiom":
            axioms.append(name)
        if name in requested:
            require(name not in kinds, f"Duplicated target {name}")
            kinds[name] = kind

    for line in stream:
        digest.update(line)
        length += len(line)
        # The exporter writes the fields of v3 expression and universe records
        # in key order. Neither record declares a constant.
        if b'"ie":' in line or b'"il":' in line:
            continue
        row = json.loads(line)
        if "in" in row:
            require(row["in"] == len(names), "Out-of-order name index")
            if "str" in row:
                node = row["str"]
                component = node["str"]
                # All requested names consist of simple, nonnumeric components.
                # An internal atom containing a dot must not match two components.
                if not component or "." in component or component.isdecimal():
                    component = f"«{component}»"
            else:
                node = row["num"]
                component = f'«{node["i"]}»'
            pre = names[node["pre"]]
            names.append(f"{pre}.{component}" if pre else component)
        elif "meta" in row:
            require(header is None, "Duplicate header")
            header = row["meta"]
            require(header["format"]["version"] == "3.1.0", "Unexpected format")
            require(header["lean"]["version"] == "4.37.0", "Unexpected toolchain")
        else:
            kind, = row
            counts[kind] += 1
            if kind == "inductive":
                for group in ("types", "ctors", "recs"):
                    for item in row[kind][group]:
                        record(item, group)
            else:
                require(kind in {"thm", "axiom", "quot", "def", "opaque"},
                        f"Unexpected declaration {kind}")
                record(row[kind], kind)
    require(header is not None, "No header")
    expected = ["Classical.choice", "Quot.sound", "propext"]
    if challenge:
        # Placeholders are part of the isolated specification only.
        expected.append("sorryAx")
    require(sorted(axioms) == expected,
            f"Unexpected axiom inventory {axioms}")
    missing = sorted(requested.difference(kinds))
    require(not missing, f"Missing targets {missing[:10]}")
    for name in theorems:
        require(kinds.get(name) == "thm", f"Missing theorem {name}")
    return {
        "theorems": len(theorems), "challenge": challenge,
        "meta": header, "sha256": digest.hexdigest(), "bytes": length,
        "declaration_groups": sum(counts.values()), "groups_by_kind": dict(counts),
        "axioms": sorted(axioms), "requested": len(requested),
        "present": len(kinds), "target_kinds": dict(Counter(kinds.values())),
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group()
    group.add_argument("--solution", action="store_true",
                       help="Check only the comparison solution and its primitives")
    group.add_argument("--challenge", action="store_true",
                       help="Check the specification, which contains placeholders")
    a = p.parse_args()
    comparison = a.solution or a.challenge
    requested = load("comparison.json")["export_targets"] if comparison else targets()
    theorems = json.loads((ROOT / "comparator.json").read_text())["theorem_names"]
    result = inventory(sys.stdin.buffer, set(requested), theorems, a.challenge)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
