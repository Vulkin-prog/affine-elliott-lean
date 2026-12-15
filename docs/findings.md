# Research log

## Edition under study

[Zenodo 25210647](https://doi.org/10.5281/zenodo.25210647). The [statement index](concordance.md) fixes the source locations. The program in `scripts/check_sources.py` verified the SHA-256 digest of every file in the release and the 27 indexed TeX spans.

No mathematical correction is inferred from this source check.

## Initial dependency audit

The published abstract explicitly assumes Dirichlet GRH. Theorem 1.1 is a uniform inverse statement for varying multiplicative functions with separate arbitrary tests of their rough parts. Corollary 1.3 is the corrected Elliott conclusion. Proving that implication and proving its input are different tasks.

The principal new analytic obligation is Proposition 2.1 for complex disk-valued triangular arrays. The ordinary Chowla theorem for a single fixed Liouville sequence does not imply that formulation. Proposition 2.2 requires only the resulting shift moments and eventual exact dilations. Missing inputs will be kept explicit at every stage. An external theorem about Dirichlet GRH would address the zero hypothesis only.
