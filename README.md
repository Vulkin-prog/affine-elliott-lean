# An inverse theorem for affine correlations of multiplicative functions

Lean 4 formalization in progress for [Brice Pouly’s paper](https://doi.org/10.5281/zenodo.25210647). [Proof status and refinements](docs/findings.md) · [Statement index](docs/concordance.md) · [Edition and digests](docs/source.json)

**Theorem 1.1 for phases.** [PhaseInverse](AffineElliott/PhaseInverse.lean) proves the full dyadic inverse theorem for completely multiplicative phases and the asymptotic formula with candidates in that case. The [optional composition](scripts/grh/WeakInverse.lean.in) also discharges Dirichlet nonvanishing. See the [proof outline](docs/findings.md#the-inverse-theorem-for-phases) and [axiom audit](docs/weak-unconditional.json).

**General inputs.** The ordinary and logarithmic forms of corrected Elliott and the estimate for varying functions are proved *from the dyadic inverse statement at α = 1*. The extension of the dyadic inverse theorem to general bounded multiplicative inputs is open in this repository. In particular, these reductions do not establish Elliott from Dirichlet GRH.

* [Model](AffineElliott/Model.lean) defines the smooth and rough parts with their full valuations, the test family and the target `SimultaneousInverse`.
* [Height](AffineElliott/Height.lean) gives an explicit inverse Vandermonde constant.
* [PrimeBudget](AffineElliott/PrimeBudget.lean) and [Cutoff](AffineElliott/Cutoff.lean) give an elementary, effective replacement for a use of Mertens' theorem.
* [Prefix](AffineElliott/Prefix.lean) uses the terminal half of one large prefix. The scale is uniform in all variable functions.
* [Elliott](AffineElliott/Elliott.lean) proves the implications for real cutoffs and for arbitrary windows of sufficiently large harmonic mass. The latter also allows the other functions and the periodic weight to vary with the window.

**Proposition 2.1.** [OneArray](AffineElliott/OneArray.lean) proves the full complex array statement with Dirichlet nonvanishing. [MixedArrays](AffineElliott/MixedArrays.lean) allows different rows at the different shifts, a moving lower endpoint and varying bounded periodic weights. The proof uses [a slowly varying multiplier](Chowla/Tuning/Slow.lean) to reduce to real moments. The [optional verification](scripts/grh/OneArray.lean.in) also discharges the zero hypothesis. See the [proof and its dependencies](docs/findings.md#recovery-of-complex-moments).

**First inverse step.** [WeakInverse](AffineElliott/WeakInverse.lean) obtains simultaneous primitive fits for a large correlation of completely multiplicative phases with arbitrary cofactor tests. For every fixed $\varepsilon>0$, one fixed $A$ suffices for conductors at most $(\log X)^A$, heights at most $X^A$ and squared distances at most $\varepsilon\log\log X$. This leaves the bounded parameters, joint frequency relations and general multiplicative inputs of Theorem 1.1. See [the estimates](docs/findings.md#first-simultaneous-inverse-step) and [optional unconditional specialization](scripts/grh/WeakInverse.lean.in).

**Lemma 3.2 and the discrete replacement.** [Subtraction](AffineElliott/Subtraction.lean) and [Missing](AffineElliott/Missing.lean) prove the two cases at the stated exponent. [Replacement](AffineElliott/Replacement.lean) proves the uniform model replacement in §4 for phase inputs. The argument [estimates twists before subtraction](docs/findings.md#twisting-before-subtraction) and uses [a common prime range](docs/findings.md#uniform-subtraction-and-the-phase-replacement-formula). Both the second-case estimate and the replacement have an [optional proof without the zero hypothesis](scripts/grh/WeakInverse.lean.in).

**Finite-prime part of §4.** [One divisor expansion](docs/findings.md#one-expansion-for-the-finite-primes) suffices even at conductor primes. [RealReduction](AffineElliott/RealReduction.lean) reduces model separation to [two real-variable estimates](AffineElliott/RealWave.lean). [LogDecay](AffineElliott/LogDecay.lean) proves [uniform decay](docs/findings.md#uniform-decay-of-the-logarithmic-integral). [GridCancellation](AffineElliott/GridCancellation.lean) gives a [van der Corput bound](docs/findings.md#period-multiples-in-van-der-corput-differencing) used in [the short-period sum estimate](AffineElliott/LogShort.lean).

**Lemma 5.1.** [AllConductors](AffineElliott/AllConductors.lean) bounds the conductors from the local lower bounds. [A second use of the phase inverse step](docs/findings.md#a-second-scale-for-the-conductor-bound) gives the result for the limit of complete residue averages. [FiniteMean](AffineElliott/FiniteMean.lean) also treats a common modulus supported at many primes.

**Arithmetic recovery.** [PhaseReduction](AffineElliott/PhaseReduction.lean) reduces the inverse theorem for phases to a precise separation estimate on discrete model sums. [The arithmetic argument](docs/findings.md#arithmetic-recovery-for-phases) bounds all conductors at once from a large finite-prime mean, then recovers the distances using the scalar amplitudes.

**Section 10.** [NativeBlocks](AffineElliott/NativeBlocks.lean) constructs an inverse family and proves the maximal block estimate for complex arrays, assuming Dirichlet nonvanishing to the right of the critical line. The detecting family is independent of the sample length. This composition includes [the final marked estimate](Chowla/Terminal/Proof.lean), [the change of length](Chowla/Ladder/Terminal.lean), [the Mellin estimate](AffineElliott/MellinTransfer.lean) and [integer interval inverse witnesses](THIRD_PARTY/OAI/README.md). See the [argument and its scope](docs/findings.md#sharp-prime-cutoff-in-the-terminal-mellin-estimate).

**Proposition 2.2.** [Sampling](AffineElliott/Sampling.lean) proves the distinguished-site estimate for arbitrary integral shifts and positive slopes. The proof uses the prefix moments at one site and eventual exact dilations at each site. It uses a new four-letter comparison with no rounding of the disk. Proposition 2.1 supplies these moments through `ArrayLimit.prefix`.

**Lemma 3.1.** [PrimeSums](AffineElliott/PrimeSums.lean) proves the full prime estimate including the principal integral, saving a logarithm. [The optional proof](scripts/grh/PrimeSums.lean.in) removes the zero hypothesis for this lemma. See the [derivation and constants](docs/findings.md) and [credits](NOTICE).

## Check the project

Use [Lean 4.37.0-rc2](lean-toolchain) and the pinned [manifest](lake-manifest.json).

```sh
lake exe cache get
lake build
python3 scripts/audit.py --check
python3 scripts/check_sources.py
python3 scripts/check_prime_sources.py
python3 scripts/check_halasz.py
```

The inverse-theorem dependency graph makes the first build lengthy. The [audit](docs/library-axioms.json) covers the named entries of the library. A conditional theorem can have only standard axioms. Its hypotheses must still be read. The source check uses the public Zenodo edition. No Palomar submission has been made.

The prime source check can also take a local checkout of [ordinary-chowla](https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d) to check the original and local digests of the vendored proofs. The [array manifest](docs/array-source.json) identifies each adapted file. [NOTICE](NOTICE) records attribution and the scope of changes.

### Optional verification without the GRH hypothesis

The following additional build retrieves the pinned sources for the 802-module dependency closure of [New.Main](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/tree/ed8973cdab5372e520a9be0f301d96791eddc615), verifies both source and port hashes, compiles the port, then checks the composition with Lean at trust level zero. It can take several hours on a new machine. Use a fresh build directory when verifying a third-party checkout.

```sh
lake env python3 scripts/grh/build.py --jobs 2
cmp docs/prime-unconditional.json .lake/grh/verified.json
lake env python3 scripts/grh/build.py --jobs 2 --arrays
cmp docs/arrays-unconditional.json .lake/grh/verified-arrays.json
lake env python3 scripts/grh/build.py --jobs 2 --weak
cmp docs/weak-unconditional.json .lake/grh/verified-weak.json
```

For the last composition the driver links all Mathlib kernel data under a second search root. It omits optional compiled interpreter files for proof modules there to stay within the memory-mapping limit on Linux. It runs Lean at trust level zero, checks the axiom set of each named result and rejects stale dependency objects.

Software under Apache-2.0. The original paper is CC BY 4.0. Formalization and accompanying research notes by OpenAI Codex (GPT-6) at the author’s request.
