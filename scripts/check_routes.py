#!/usr/bin/env python3
"""Follow local constant dependencies in ElliottSolution after building it.

Use the private module data of a trusted checkout. The graph includes names
in types and terms. It deliberately stops at other libraries, retaining the
distinguished imported constant New.grh. No new proofs are generated.
"""
from collections import deque
from pathlib import Path
import argparse
import json
import os
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from check_replay import IMPORTS, ROOT, compact_tree, require, sources
from proof_map import INDEX

WALK = r"""import Lean
open Lean

def localDecl (env : Environment) (n : Name) : Bool := Id.run do
  if n == `New.grh then return true
  let some i := env.getModuleIdxFor? n | return false
  let m := env.header.moduleNames[i.toNat]!
  return m == `ElliottSolution || (`AffineElliott).isPrefixOf m

def main (targets : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `ElliottSolution }] {}
  let mut queue := (targets.map String.toName).toArray
  let mut seen : NameSet := {}
  let mut n := 0
  while n < queue.size do
    let name := queue[n]!
    n := n + 1
    if seen.contains name then continue
    seen := seen.insert name
    unless localDecl env name do throw <| IO.userError s!"Unexpected declaration {name}"
    if name == `New.grh then
      IO.println (toJson #[name.toString] |>.compress)
      continue
    let some info := env.checked.get.find? name
      | throw <| IO.userError s!"Missing {name}"
    let children := (info.getUsedConstantsAsSet.toArray.filter (localDecl env)).qsort Name.lt
    queue := queue ++ children
    IO.println (toJson (#[name.toString] ++ children.map Name.toString) |>.compress)
"""
DOCS = ROOT / "docs"
CONFIG = json.loads((ROOT / "comparator.json").read_text())
TARGETS = CONFIG["theorem_names"]
LIB = json.loads((DOCS / "library-axioms.json").read_text())


def read_graph(data):
    graph = {}
    for line in data.splitlines():
        name, *children = json.loads(line)
        require(name not in graph, "Duplicate node " + name)
        graph[name] = sorted(set(children))
    require(set(TARGETS) <= set(graph), "Missing solution theorem")
    require(all(all(c in graph for c in v) for v in graph.values()), "Incomplete graph")
    return graph


def graph_from_build():
    with tempfile.TemporaryDirectory() as d:
        temp = Path(d)
        inspector = temp / "Inspect.lean"
        inspector.write_text(WALK)
        imports = temp / "Imports.lean"
        imports.write_text(IMPORTS)
        rows = subprocess.check_output(
            ["lake", "env", "lean", "--run", str(imports), CONFIG["solution_module"]],
            cwd=ROOT, text=True).splitlines()
        summary, modules = sources(rows)
        evidence = json.loads((DOCS / "comparison.json").read_text())
        require(summary == evidence["closure"]["Solution"], "Different solution sources")
        compact_tree(temp, modules)
        lp = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                     cwd=ROOT, text=True).strip()
        env = dict(os.environ, LEAN_PATH=str(temp) + os.pathsep + lp)
        return read_graph(subprocess.check_output(
            ["lean", "-j1", "--run", str(inspector), *TARGETS],
            cwd=ROOT, env=env, text=True))


def shortest(graph, start):
    parent = {start: None}
    todo = deque([start])
    while todo:
        name = todo.popleft()
        for child in graph[name]:
            if child not in parent:
                parent[child] = name
                todo.append(child)
    return parent


def link(name):
    shown = name.removeprefix("AffineElliott.")
    if name in TARGETS:
        tag = name.split(".")[-1]
        file = CONFIG["solution_module"] + ".lean"
        pattern = "^theorem " + tag + r"\b"
    else:
        tag = shown
        file = LIB[name]["file"]
        pattern = r"^(?:theorem|lemma) (?:[^\s]+\.)?" + re.escape(name.rsplit(".", 1)[1]) + r"\b"
    text = (ROOT / file).read_text()
    loc = list(re.finditer(pattern, text, re.M))
    line = "#L" + str(text[:loc[0].start()].count("\n") + 1) if len(loc) == 1 else ""
    return f"[`{tag}`](../{file}{line})"


def theorem(name):
    return name in LIB and LIB[name]["kind"] in {"theorem", "lemma"}


def generate(graph):
    parents = {name: shortest(graph, name) for name in TARGETS}
    directions = {"heights", "two_slow"}
    numbered = {}
    for title, (names, _) in INDEX.items():
        for short in names.split():
            name, = [n for n in LIB if n.endswith("." + short) and theorem(n)]
            numbered[name] = title.split()[1]
    lines = [
        "# How the ten statements use the library", "",
        "The [solution](../ElliottSolution.lean) supplies [the proof of Dirichlet nonvanishing](../AffineGRH/New/Reduction/OneSidedBound.lean) directly in eight proofs. The height bound uses the translation parameters and linear algebra. The obstruction with two slow cutoffs is obtained by constructing the tests. Neither of those two proofs calls `New.grh`.", "",
        "Select a theorem in the first column to see its exact statement and proof. The next column gives the directly cited public theorems in [the library](library-axioms.json). The last column counts distinct named library theorems reachable from each target. The rows overlap.", "",
        "| Compared statement | Direct public theorems | Calls `New.grh` | Reachable theorems |",
        "|---|---|:---:|---:|",
    ]
    for root in TARGETS:
        seen = parents[root]
        direct = [n for n in graph[root] if theorem(n)]
        usage = "New.grh" in graph[root]
        require(usage == ("New.grh" in seen) == (root.split(".")[-1] not in directions),
                "Nonvanishing dependency changed for " + root)
        references = ", ".join(map(link, direct))
        count = sum(theorem(n) for n in seen)
        lines.append(f"| {link(root)} | {references} | {'Yes' if usage else 'No'} | {count:,} |")
    lines.extend([
        "", f"Together these statements reach **{sum(theorem(n) for n in graph):,}** distinct named theorems in the analytic library. The proof of Dirichlet nonvanishing is counted separately from that library.", "",
        "## Reading the proof of the corrected conjecture", "",
        "The fixed-shift theorem uses ordinary and logarithmic cancellation. The two branches meet at the inverse theorem. The following paths show where to enter the proof, starting with [the statement corresponding to both parts of Conjecture 1.3](../ElliottChallenge.lean). Each arrow is a direct dependency in Lean. The starting point of each row after the first occurs on a previous row.", "",
    ])
    seen = parents["AffineElliott.Registration.corrected"]
    shown = {"AffineElliott.Registration.corrected"}
    for label, steps in EXAMPLES:
        names = ["AffineElliott." + n for n in steps.split()]
        require(names[0] in shown and all(n in seen for n in names), "Disconnected path " + label)
        for start, end in zip(names, names[1:]):
            require(end in graph[start], "No direct reference from " + start + " to " + end)
        route = " → ".join(map(link, names))
        shown.update(names)
        lines.append(f"* **{label}.** {route}")
    lines.extend(["", "For instance, the replacement step uses a mixed version of the array estimate. This is why one reaches the argument of Proposition 2.1 through [the mixed estimate](../AffineElliott/MixedArrays.lean) even though the one-array statement itself is absent from the list below. The ordinary and harmonic branches use the pointwise inverse theorem `inverse_at`. The separate entry `inverse` in the table above calls its simultaneous version."])
    lines.extend(["", "## Relation to the 27 numbered results", "",
                  "A number appears below if at least one public theorem listed for it in the [proof map](proof-map.md) occurs on a dependency path. Several formal statements may correspond to one numbered result. A path can reach an auxiliary part of a result without calling its final formulation. Alternative derivations and examples can be checked in the library without being used by any of the ten proofs.", ""])
    for root in TARGETS:
        numbers = list(dict.fromkeys(t for n, t in numbered.items() if n in parents[root]))
        lines.append(f"* {link(root)} reaches " + (", ".join(numbers) if numbers else "no indexed endpoint") + ".")
    lines.extend(["", "## Reproducing the graph", "",
                  "After `lake build ElliottSolution`, run `python3 scripts/check_routes.py --check` in a trusted checkout. The [script](../scripts/check_routes.py) reads the private kernel data for each declaration and follows the constants in its type and value, including any local helper declarations. It retains the modules `ElliottSolution` and `AffineElliott.*` and the particular external endpoint `New.grh`. The traversal stops at all other library boundaries. It omits no such boundaries from the [kernel checks](comparison.md), which are separate.", "",
                  "These are dependencies of the chosen proofs. Other proofs might use different ingredients. Counts exclude private helpers and imported libraries. They give no estimate of difficulty, originality or the minimum assumptions of the statements.", ""])
    return "\n".join(lines)


EXAMPLES = [
    ("Ordinary averages", "Registration.corrected corrected_elliott elliott_ordinary inverse_at"),
    ("Harmonic averages", "corrected_elliott elliott_log inverse_at"),
    ("Magnitudes", "inverse_at large_realization joint_deficit deficit_prefix large_smooth_inverse complete_halasz"),
    ("Phases", "inverse_at phase_inverse phase_reduction large_model"),
    ("Separation of the phases", "phase_inverse model_separation"),
    ("Initial fits", "large_model weak_phase_inverse PhaseInstance.fits joint_vanish distinguished_sampling"),
    ("Replacement", "large_model phase_replacement_uniform phase_replacement"),
    ("Subtraction", "phase_replacement subtraction_control subtraction_estimate"),
    ("Array estimate", "phase_replacement ArrayLimit.prefix ArrayLimit.mixed mixed_arrays"),
]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Compare with the recorded paths")
    args = parser.parse_args()
    result = generate(graph_from_build())
    out = DOCS / "routes.md"
    if args.check:
        require(result == out.read_text(), "Regenerate docs/routes.md")
        print("Checked dependency paths for", len(TARGETS), "statements")
    else:
        out.write_text(result)
