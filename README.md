# An inverse theorem for affine correlations of multiplicative functions

Lean 4 formalization in progress for [Brice Pouly’s paper](https://doi.org/10.5281/zenodo.25210647). [Proof status and refinements](docs/findings.md) · [Statement index](docs/concordance.md) · [Edition and digests](docs/source.json)

**Conditional result.** The ordinary and logarithmic forms of corrected Elliott and the estimate for varying functions are proved *from the dyadic inverse statement at α = 1*. The dyadic inverse theorem itself is open in this repository. In particular, these reductions do not establish Elliott from Dirichlet GRH.

* [Model](AffineElliott/Model.lean) defines the smooth and rough parts with their full valuations, the test family and the target `SimultaneousInverse`.
* [Height](AffineElliott/Height.lean) gives an explicit inverse Vandermonde constant.
* [PrimeBudget](AffineElliott/PrimeBudget.lean) and [Cutoff](AffineElliott/Cutoff.lean) give an elementary, effective replacement for a use of Mertens' theorem.
* [Prefix](AffineElliott/Prefix.lean) uses the terminal half of one large prefix. The scale is uniform in all variable functions.
* [Elliott](AffineElliott/Elliott.lean) proves the implications for real cutoffs and for arbitrary windows of sufficiently large harmonic mass. The latter also allows the other functions and the periodic weight to vary with the window.

## Check the project

Use [Lean 4.37.0-rc2](lean-toolchain) and the pinned [manifest](lake-manifest.json).

```sh
lake exe cache get
lake build
python3 scripts/audit.py --check
python3 scripts/check_sources.py
```

The [audit](docs/library-axioms.json) covers the named entries of the library. A conditional theorem can have only standard axioms. Its hypotheses must still be read. The source check uses the public Zenodo edition. No Palomar submission has been made.

Software under Apache-2.0. The original paper is CC BY 4.0. Formalization and accompanying research notes by OpenAI Codex (GPT-6) at the author’s request.
