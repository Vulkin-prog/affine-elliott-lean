# What was checked for the ten statements

[Lake report](comparator-report.json) · [Inputs, versions and measurements](comparison.json) · [Isolated specification](isolated-challenge.json) · [Mathematical statements](../README.md) · [Proof map](proof-map.md)

The comparison accepted all ten statements in [comparator.json](../comparator.json), including the simultaneous inverse theorem and both parts of the corrected Elliott conjecture. The solution supplies the nonvanishing theorem, so these statements have **no GRH argument**. The three axioms used are `propext`, `Classical.choice` and `Quot.sound`. The [composition audit](registration-axioms.json) checks `New.grh` and the unconditional specializations separately. Follow the [dependency paths](routes.md) to see how each statement uses the library.

## What goes into the comparison

The [baseline sources](https://github.com/Vulkin-prog/affine-elliott-lean/tree/0002e755eb81e6703d4785d8d3e7d008e87686cc) use Lean 4.37.0. The [measurement record](comparison.json) identifies the compiler, Mathlib revision, exact binaries and the tree of all 4,951 Lean files by digest. The five targets were rebuilt starting without project objects. Mathlib used its release cache. The recorded successful build followed incremental repairs.

* **Specification.** [ElliottChallenge](../ElliottChallenge.lean) imports six Mathlib modules directly, in addition to Lean's initialization. Its full list of 4,552 files comprises one local source, 1,804 toolchain sources and 2,747 sources from the pinned packages. A second build in Bubblewrap, with only that project source, no network and no submitted Lake execution, reproduced the same 81,862,240-byte export. We checked every package file against its Git blob and hashed the toolchain sources. The ten placeholders belong to the specification.
* **Solution.** [ElliottSolution](../ElliottSolution.lean) reaches 4,513 project modules and 15,820 modules overall. It has no import of the specification. Its export contains 6,168,478,199 bytes. [Inventory checks](../scripts/check_inventory.py) on both exports locate the ten theorems and all 33 other required declarations. The solution contains no `sorryAx`.
* **Source identity.** The source digests hash a list sorted by relative path. Each line consists of the SHA-256 digest of the bytes, two spaces, the path and a line feed. The separate import digests in the record cover project files reachable under each root. The full tree digest also covers the additional proofs.

## Local kernel replay

| Operation | Outcome | Elapsed |
|---|---|---:|
| Sandboxed `lake comparator` | Statement comparison, axiom policy and Lean kernel passed | 4,518 s |

Lake ran on the two existing exports. It reports the separate dependency, compilation and export stages as skipped. The comparison includes a full kernel replay of the solution and is local. Determining whether the types express the intended mathematics requires a further reading of the [definitions and quantifiers](../ElliottChallenge.lean).

## Reproduction and optional independent checks

Use a trusted checkout on a machine with Lean 4.37.0 and the pinned dependencies. The first command only reads the files and compares the local records. The portable specification check after the cache fetch uses no project proofs and assumes a trusted installation. It checks the source digest, all nine dependency revisions and, with `--hash`, the exported bytes. The separate local isolation test above used an OS sandbox.

```sh
python3 scripts/check_replay.py --records-only
lake exe cache get
python3 scripts/check_challenge.py --hash
lake build ElliottChallenge ElliottSolution AffineElliott ElliottUnconditional ElliottExtensions
python3 scripts/check_registration.py --check
python3 scripts/audit.py --check
python3 scripts/proof_map.py --check
python3 scripts/check_routes.py --check

out="$(mktemp -d)"
python3 scripts/check_replay.py --export "$out" --compact
python3 scripts/check_inventory.py --challenge < "$out/Challenge.jsonl"
python3 scripts/check_inventory.py --solution < "$out/Solution.jsonl"
lake comparator --json --challenge-from-export "$out/Challenge.jsonl" \
  --solution-from-export "$out/Solution.jsonl"
con-ron --verified --jobs=2 --progress=60s "$out/Solution.jsonl"
con-leche --verified --jobs=2 --progress=60s --compare \
  "$out/Challenge.jsonl" "$out/Solution.jsonl"
leanchecker --from-export "$out/Solution.jsonl"
python3 scripts/check_replay.py --hash "$out"
```

The commands for con-ron, con-leche and a separate invocation of leanchecker are additional tests. The table above reports only the comparison performed by Lake.

Byte comparisons are optional checks of identity with this run. A different ordering or generated name can change an export digest. In that case run a new comparison on the new pair. For the advisory replay, use the [NanoDa settings at the revision used here](https://github.com/PalomarRegistry/PalomarSubmission/blob/371b10270cd842146ac1d535cfa756092da526ff/scripts/verify_submission.py).

## Resource and isolation notes

* Allow several hours for the project build. The solution export alone needs about 6.17 GB uncompressed. Its exporter reached 12.7 GiB resident here, including memory-mapped files. Run large replays one at a time. The local runs used lossless compression between steps. Lake read two copies of the solution through a named pipe, one for comparison and one for its kernel. Each stream was checked against the recorded length and SHA-256. The commands above use a regular file.
* The host limit `vm.max_map_count` was 65,530. The `--compact` option prepends a temporary directory of links to the **same** project and Mathlib `.olean`, `.olean.server` and `.olean.private` files, followed by the ordinary Lake paths. This avoids loading optional native intermediate code files for those modules during export. The option makes no change to the project build or the machine's limit.
* Lake ran with Bubblewrap. Because this host lacked `/run/user`, a wrapper supplied a fresh `/run` mount inside the new namespace after `--ro-bind / /` and kept all Lake sandbox arguments. Lake reported `sandboxed: true`.

[Challenge rendering](rendering.json) checks how Verso displays the specification. Only the registry runs its own mechanical verification and editorial review of the pinned public source.
