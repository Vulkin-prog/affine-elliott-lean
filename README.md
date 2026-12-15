# An inverse theorem for affine correlations of multiplicative functions

Lean 4 project for Brice Pouly’s [paper on Zenodo](https://doi.org/10.5281/zenodo.25210647). The target is a single Palomar record covering this paper.

**Status — source mapping.** The [concordance](docs/concordance.md) locates 27 statement environments by PDF page and TeX file. The edition, archive and PDF digests are fixed in the [source manifest](docs/source.json). Run `python3 scripts/check_sources.py` to verify the release. There is no claim of Lean coverage or registry acceptance at this stage.

The toolchain is [Lean 4.37.0-rc2](lean-toolchain), with Mathlib at the corresponding release candidate. The [research log](docs/findings.md) tracks changes to hypotheses, mathematical improvements, corrections and obstacles as proofs are developed.

Software is licensed under [Apache-2.0](LICENSE). The paper and its headings retain [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). OpenAI Codex (GPT-6) prepared the index and project files at the author’s request.
