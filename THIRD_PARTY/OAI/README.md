# OpenAI progressions sources

The files in [OAI/Combinatorics/Progressions](../../OAI/Combinatorics/Progressions) come from [openai/math, revision `0a7d702ba75db81ba09de7600adeefcd637588c1`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Combinatorics/Progressions). They are distributed under the [Apache License 2.0](LICENSE).

The selection follows the imports of the Chowla proof. It includes the [integer interval inverse theorem](../../OAI/Combinatorics/Progressions/Lattices/NativeIntegerIntervalInverse.lean) and the rational filtered nilmanifold estimates used in the proof. The corresponding paper is [Quasipolynomial Bounds for Arithmetic Progressions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf).

The files came through [Vlado Vojdanovski’s ordinary-chowla](https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d), where the Lean 4.35.0 port exposes imports, splits some lemmas and updates Mathlib proofs. This repository uses the dependency closure for the inverse witnesses, ported to Lean 4.37.0-rc2. The [array manifest](../../docs/array-source.json) records changes relative to that 4.35.0 port. The original notices remain in the files.
