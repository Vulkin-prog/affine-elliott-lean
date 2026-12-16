# Local comparison of the ten principal statements

[Report from Lake](comparator-report.json) · [File digests, tools and timings](comparison.json) · [Statement list](../comparator.json) · [Source-to-proof map](proof-map.md)

On 16 December 2026 the local comparison accepted the ten statements, including the inverse theorem and the ordinary and logarithmic forms of corrected Elliott. These ten proofs have **no GRH argument**. They apply the conditional theorems to the imported proof of the nonvanishing assertion. The only permitted axioms were `propext`, `Quot.sound` and `Classical.choice`.

| Operation | Result |
|---|---|
| Lean 4.37.0-rc2 exports | 81,484,897 bytes for the specification and 6,167,806,733 for the solution |
| Sandboxed `lake comparator`, from the two exports | Statement comparison, axiom policy and Lean kernel all passed |
| Separate `leanchecker --from-export` replay of the solution | Exit 0 in 3,529 s |
| `con-ron --verified` | Accepted 257,347 declarations in 809 s |
| `con-leche --verified --compare` | Accepted 17,443 declarations on the challenge side, justified all ten obligations and accepted 257,347 declarations on the solution side in 572 s |
| NanoDa, advisory | Completed in 1,084 s, exit 0 |

Lean's kernel inside Lake and the separate Lean replay use the same implementation. The entries in the table concern the **same pair of local exports**. Lake explicitly reports the build, dependency and export stages as skipped because its inputs were existing files. The builds and exports were run separately. The ten `sorry` entries occur in the specification. Its local definitions are elaborated with Mathlib alone. The solution imports none of this file. No result here certifies interpretation of an informal statement. In particular a second kernel cannot detect an incorrectly stated hypothesis.

## What the source check covers

The project modules under the two roots match their bytes at [a1f6efa](https://github.com/Vulkin-prog/affine-elliott-lean/tree/a1f6efa4ad16974815c5cfdedf44cd600025dc45). The subsequent changes through [56a983e](https://github.com/Vulkin-prog/affine-elliott-lean/tree/56a983e6dcacffe6e54d1ebd0c7a5dd91dac127b) preserved all 4,513 project modules in the solution and the single project module in the specification. They added, among other results, a proof of the full terminal power estimate outside the comparison. The library and the other unconditional specializations have their own [audit](registration-axioms.json).

After a build, [the check script](../scripts/check_replay.py) uses Lean to traverse the import headers. For each root it hashes a list sorted by relative source path. A line consists of the SHA-256 digest of the source, two spaces, the path and a line feed. There are 15,733 modules including dependencies under `ElliottSolution` and 4,500 under `ElliottChallenge`. The check also compares the pinned toolchain and Lake manifest, the two top-level modules, the target list and the comparator report. This leaves the provenance of dependency artifacts to a fresh build. A changed export digest requires a fresh comparison.

## Reproduction

Use an isolated checkout with the pinned toolchain on PATH. A first build of this project is large. Allow several hours, and at least 7 GB of extra disk for uncompressed exports alone. The observed peak resident set of `leanexport` on the solution was about 13.5 GiB. Avoid other heavy jobs during that step.

```sh
lake exe cache get
lake build ElliottChallenge ElliottSolution
python3 scripts/check_replay.py
out="$(mktemp -d)"
python3 scripts/check_replay.py --export "$out" --compact
lake comparator --json --challenge-from-export "$out/Challenge.jsonl" \
  --solution-from-export "$out/Solution.jsonl"
con-ron --verified --jobs=2 --progress=60s "$out/Solution.jsonl"
con-leche --verified --jobs=2 --progress=60s --compare \
  "$out/Challenge.jsonl" "$out/Solution.jsonl"
leanchecker --from-export "$out/Solution.jsonl"
python3 scripts/check_replay.py --hash "$out"
```

The last line is an optional byte-for-byte comparison. Build-dependent differences in generated names or ordering can change hashes. Judge any fresh pair of exports with the actual comparison and kernel replays.

* On this host `vm.max_map_count` was 65,530. The initial full-path solution export failed while mapping module files. The successful solution export used a temporary search path consisting of links to the **same** project and Mathlib `.olean`, `.olean.server` and `.olean.private` files, followed by the ordinary Lake paths. It omitted the optional `.ir` and `.ir.sig` files for those modules during export only. The exporter, compiler, modules and system settings were unchanged. The `--compact` switch implements this arrangement. A host with room for all mappings can omit it.
* The Lake comparator ran with Bubblewrap. This host lacked `/run/user`. A wrapper inserted `--tmpfs /run` inside the new mount namespace after `--ro-bind / /` so that Lake could mount `/run/user`. All Lake sandbox arguments were retained. The report records `sandboxed: true`.
* The separate con-ron and NanoDa replays used the Bubblewrap command builder from [PalomarSubmission](https://github.com/PalomarRegistry/PalomarSubmission/tree/e54accd4d2753bddebc7a485cad6f6ca73ec6df5), with a read-only input and no network. Local address-space limits were 12,000 MiB for con-ron and 60% of 16 GiB for NanoDa. The time limits were 3,600 and 1,800 seconds. NanoDa used four threads, file input, the three permitted axioms above, natural and string extensions enabled and `unpermitted_axiom_hard_error` set to false. The axiom check is supplied by the comparison and explicit Lean inventories.

The [local rendering record](rendering.json) concerns presentation of the challenge. The registry still has to fetch a pinned public commit, build its own canonical challenge and solution in its own environment, verify the sources and run its checks. This project has not been submitted by the agent.
