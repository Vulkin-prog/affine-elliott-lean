# Local checks with Lean 4.37.0

The [stable release](../lean-toolchain) and [pinned Mathlib](../lake-manifest.json) were used for all 4,951 project files. The build started without project objects, used the Mathlib release cache and completed after incremental porting changes. The [source baseline](https://github.com/Vulkin-prog/affine-elliott-lean/tree/0002e755eb81e6703d4785d8d3e7d008e87686cc) includes the proofs of the moving cutoff criterion and both Haar estimates.

The [axiom inventory](registration-axioms.json) covers the proof of Dirichlet nonvanishing, 109 unconditional specializations and the ten [comparison targets](../comparator.json). The ten proofs use only `propext`, `Classical.choice` and `Quot.sound`. The [dependency paths](routes.md) show where eight of them directly invoke `New.grh`. The [proof map](proof-map.md) covers all 27 numbered statements.

| Export | Modules including dependencies | Local modules | Bytes | Required names present |
|---|---:|---:|---:|---:|
| [Challenge](../ElliottChallenge.lean) | 4,552 | 1 | 81,862,240 | 43 / 43 |
| [Solution](../ElliottSolution.lean) | 15,820 | 4,513 | 6,168,478,199 | 43 / 43 |

The [isolated build](isolated-challenge.json) of the specification produced the same bytes as the project build. The specification contains ten placeholders. The solution imports none of it. The two [inventories](comparison.json) record the target kinds, axiom sets, byte lengths and SHA-256 digests. The extra 33 names are required by the comparator alongside the ten selected theorems.

The local sandboxed comparator is replaying the solution. Its final verdict and the separate Palomar workflow remain outstanding. [Earlier reports](history/lean-4.37.0-rc2/) concern a different Lean release.

## Reproduction

After the build in the [README](../README.md#check-the-project), the following commands verify the sources and produce both exports in a fresh directory. Allow at least 7 GB for these two files alone. The compact option uses the same kernel objects via a temporary directory of links on machines with low mapping limits.

```sh
python3 scripts/check_replay.py --exports-only --records-only
out="$(mktemp -d)"
python3 scripts/check_replay.py --exports-only --export "$out" --compact
python3 scripts/check_replay.py --exports-only --hash "$out"
lake comparator --json --challenge-from-export "$out/Challenge.jsonl" \
  --solution-from-export "$out/Solution.jsonl"
```
