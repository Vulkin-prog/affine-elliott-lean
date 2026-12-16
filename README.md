# An inverse theorem for affine correlations of multiplicative functions

[Lean 4.37.0](lean-toolchain) · [Mathlib `b19a33db3379`](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) · Formalization of [Brice Pouly’s paper](https://doi.org/10.5281/zenodo.25210647). [Corrections and strengthenings](docs/revisions.md) · [Research log](docs/findings.md) · [Proof map for all 27 results](docs/proof-map.md) · [Statement index](docs/concordance.md) · [Edition and digests](docs/source.json)

**Theorem 1.1 and the corrected Elliott conjecture.** [Inverse](AffineElliott/Inverse.lean) proves simultaneous inversion for arbitrary multiplicative functions in the closed unit disk, then derives Corollaries 1.2 and 1.3. The [mathematical library](AffineElliott.lean) makes the Dirichlet nonvanishing input explicit. The same Lake build provides [the proof of this input](AffineGRH/New/Reduction/OneSidedBound.lean), [the consequences](ElliottUnconditional.lean) and [the extensions](ElliottExtensions.lean). See [the argument](docs/findings.md#general-multiplicative-functions-and-corrected-elliott) and [the axiom audit](docs/registration-axioms.json).

**Palomar candidate.** One [record](formalization.yaml) covers ten [statements](ElliottChallenge.lean). Their [proofs](ElliottSolution.lean) use the original definitions from the library. The challenge is a separate, Mathlib-only specification. Its ten placeholders occur only there. The solution never imports it. The **Lean 4.37.0 build and axiom checks passed**. The [local comparison](docs/comparison.md) accepted all ten statements, including the kernel replay. The [manual Palomar workflow](.github/workflows/palomar.yml) checks a chosen public commit separately. The [dependency paths](docs/routes.md) show where the proofs use nonvanishing and how to trace both conclusions of corrected Elliott to the affine inverse theorem. See the [rendering check](docs/rendering.json) and the [comparison target list](comparator.json). The [isolated statement build](docs/isolated-challenge.json) has the same export as the project build. These are local checks. A registry decision requires its own run.

| Result | With the nonvanishing hypothesis | With its proof supplied |
|---|---|---|
| Simultaneous inverse theorem | `simultaneous_inverse` | `simultaneous_inverse_unconditional` |
| Varying functions | `varying_functions` | `varying_functions_unconditional` |
| [Asymptotic Elliott, KMT Conjecture 2.12](docs/findings.md#asymptotic-elliott-with-two-cutoffs) | `kmt_elliott` | `kmt_elliott_unconditional` |
| [Corrected Elliott, both parts of Tao–Teräväinen Conjecture 1.3](docs/findings.md#both-parts-of-the-corrected-elliott-conjecture) | `corrected_elliott` | `corrected_elliott_unconditional` |
| Ordinary Elliott | `elliott_ordinary` | `elliott_ordinary_unconditional` |
| Logarithmic Elliott | `elliott_log` | `elliott_log_unconditional` |

All six statements use the namespace `AffineElliott`. The [definitions](AffineElliott/Model.lean) specify the quantifiers, including the uniform height range in the strong nonpretentiousness condition. The [proof map](docs/proof-map.md) covers all 27 numbered statements, including the nine theorems. It links each statement to its proof and explains the formal conventions.

## Reading the ten compared statements

Write $L_j(n)=a_j n+b_j$ with positive integer $a_j$ and integer $b_j$. The $k\ge1$ numbers $\beta_j=b_j/a_j$ are distinct. The forms and the positive period of the optional weight are fixed. A multiplicative function is one at one and multiplicative on coprime positive integers. A zero argument or a negative one contributes zero to the mean. The convention also allows a direct comparison with statements made only for positive arguments, since at most a fixed initial segment changes. A completely zero factor, if called multiplicative under another convention, gives zero correlations immediately.

The squared distance at $Y$ is the sum of $(1-\operatorname{Re}(f(p)\overline{g(p)}))/p$ over primes $p\le Y$. A twist is $g(n)=\chi(n)n^{it}$. The condition `Strong` requires, for each fixed character, divergence of the infimum of this distance over **all** $|t|\le Y$ as $Y\to\infty$. Testing just fixed $t$ would change the problem.

| Name in `AffineElliott.Registration` | What is asserted |
|---|---|
| `inverse` | If the absolute sum on any interval in $[X,2X]$ is at least $\delta X$, each factor has bounded squared distance at its own cutoff to a primitive twist of bounded conductor. At every degree $0\le l<k$, the sum of $\beta_j^l t_j$ is $O(X^l)$. All bounds are simultaneous. |
| `heights` | Inverting these moments bounds each frequency by a constant times $X^{k-1}$. Only the distinct translations enter the extra constant. |
| `varying` | For $k\ge2$ choose the accuracy first and then a sufficiently large fixed $A$. At large $X$, one factor at squared distance at least $A$ from every twist of modulus at most $A$ and height at most $AX^{k-1}$ gives a small prefix sum. Here the prime cutoff is also $AX^{k-1}$. |
| `asymptotic` | For distinct natural shifts, [KMT, Conjecture 2.12](https://arxiv.org/pdf/2304.05344v2) measures the distance itself at $X$. This version allows $X\ge A\ge A_0$ simultaneously, including $k=1$. |
| `corrected` | For fixed functions at distinct integer shifts, the two normalized means in [Tao–Teräväinen, Conjecture 1.3](https://arxiv.org/pdf/1809.02518v2#page=2) tend to zero if one site is strongly nonpretentious. The exact denominators are the number of positive integers and the sum of their reciprocals. |
| `ordinary` | One fixed strong site suffices for general affine forms, even with the other factors and the bounded periodic weight varying with $X$. The prefix sum is divided by $X$. |
| `logarithmic` | The same cancellation holds with harmonic weights on moving windows whose harmonic mass diverges. The other factors may depend on the window. |
| `separate` | Separate bounded tests of a site's complete large-prime part and Liouville sign have a product mean up to $o(1)$, allowing one arbitrarily slow divergent cutoff. This says nothing about arbitrary joint tests of all labels. |
| `two_slow` | On consecutive integers one pair of tests at each large integer scale works for every pair of cutoffs from one to $(\log N)^A$. The marginal means can be arbitrarily small while the absolute discrepancy approaches at least $1/\max(1,A)^2$. |
| `prime_bias` | Under an eventual lower bound of order $\sqrt{\log\log X}$ for the modulus of the complex sum of $f(p)\overline{g(p)}/p$ at one fixed primitive twist, divergence from that twist alone is equivalent to `Strong`. A large bias just along a subsequence does not meet the hypothesis. |

In `inverse` the function acts on the part with primes at most $y_j$ and a separate arbitrary disk-valued test acts on the complementary part. Both parts retain prime powers. This includes the unmarked product. The cutoff range is $\exp((\log X)^\alpha)\le y_j\le X$ for fixed $0<\alpha\le1$. Site functions and tests may depend on $X$. In `separate` the same range applies at all but the exceptional site. The main term includes interval length divided by $X$, the period mean and one prefix mean per site with a fresh fair sign. The error is absolute, including on short intervals.

### Sources, proof changes and limits

The main target is [Pouly, first edition](https://doi.org/10.5281/zenodo.25210647). The varying-height problem and its three-term example go back to [Matomäki–Radziwiłł–Tao, Remark 1.9](https://arxiv.org/abs/1503.05121v3). The distinct-shift condition matters even for Liouville. The comparison with [Tao's 2015 note](https://terrytao.wordpress.com/2015/10/30/a-small-remark-on-the-elliott-conjecture/) is restricted to distinct shifts and the unit disk.

The analytic proof adapts [Vojdanovski's ordinary Chowla formalization](https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d), using also [OpenAI Math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). A single fixed sign sequence does not yield the array theorem by substitution. The argument transports the length estimates to complex arrays with varying prime phases, passes through real projections and uses a finite four-letter sampling inequality. It then subtracts a model while retaining exact small-prime dilations and recovers the simultaneous moments. The proof uses the nonvanishing theorem discussed below. Auxiliaries on Mal'cev coordinates use [Formal Papers & PaperLib](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819). They start in global coordinates with a rational basis. They do not construct a global chart on an arbitrary abstract Lie group.

The inverse-square obstruction strengthens the first edition. [Pouly, Theorem 7.1 of the subsequent product criterion](https://doi.org/10.5281/zenodo.25212956) also gives this constant. The present proof additionally controls the two marginal means. The prime-bias test was derived in this project. No priority claim is made for either refinement. [Source pins and roles](formalization.yaml), [notices](NOTICE) and the [mathematical log](docs/findings.md) distinguish reuse, adaptation and new arguments. The ten compared proofs use only propositional extensionality, classical choice and quotient soundness. The paper author requested the work. Codex (OpenAI GPT-6) developed and checked the proofs, including the dependency ports. There has been no independent human review of this formalization reported here.

## Results in the library

**Character levels.** At [bounded conductor](docs/findings.md#a-conductor-bound-with-no-bound-on-the-modulus), one may test strong nonpretentiousness uniformly over characters of arbitrarily large level. [InducedDistance](AffineElliott/InducedDistance.lean) gives the exact minimum and [RepeatedShift](AffineElliott/RepeatedShift.lean) illustrates the sharp factor of two and the need for distinct shifts.

**A sharp cutoff criterion for Corollary 1.2.** Let $X,Z\to\infty$ independently. Test squared distances up to $Z$ at threshold $A$, moduli at most $A$ and heights at most $AX^{k-1}$. [MovingCriterion](AffineElliott/MovingCriterion.lean) gives uniform cancellation exactly when $A-\log(\log\max(X,Z)/\log X)\to+\infty$. See the [proof and counterexample](docs/cutoffs.md), which also cover primitive characters alone, one form and periodic weights. [FrequencyBudget](AffineElliott/FrequencyBudget.lean) preserves the simultaneous moment bounds in Theorem 1.1.

**A further criterion for Corollary 1.3.** [PersistentBias](AffineElliott/PersistentBias.lean) reduces strong nonpretentiousness to divergence from one fixed twist if the modulus of the corresponding prime sum is at least a positive multiple of $\sqrt{\log\log X}$ at every sufficiently large cutoff. [Argument and comparison](docs/findings.md#a-single-test-from-a-persistent-prime-bias) · [Example at this scale](AffineElliott/BiasExample.lean).

**Theorem 1.4.** [Separate](AffineElliott/Separate.lean) proves the product law for arbitrary sign and rough-part tests, including one arbitrarily slow cutoff. See the [proof](docs/findings.md#separate-observations) and [unconditional verification](docs/registration-axioms.json).

**Two slow thresholds.** [TwoSlow](AffineElliott/TwoSlow.lean) proves the counterexample in §6. For every fixed $A>0$ and $\varepsilon>0$, [IndependentCuts](AffineElliott/IndependentCuts.lean) gives two tests that work for all $1\le y_1,y_2\le (\log N)^A$ simultaneously once $N$ is large. Both marginal means are at most $\varepsilon$ in modulus. The discrepancy is at least $1/\max(1,A)^2-\varepsilon$. The [proof](docs/findings.md#an-inverse-square-lower-bound-with-independent-cutoffs) is unconditional.

**Corollary 6.1.** [JointBillingsley](AffineElliott/JointBillingsley.lean) proves convergence in law of the entire ordered prime-factor lists with their Liouville signs, including every fixed residue class. The [one-integer proof](AffineElliott/Billingsley.lean) gives the explicit error $64K/\sqrt{1+\log X}$ for $K$-Lipschitz tests. The [construction of PD(1)](docs/findings.md#ordered-prime-factors-and-the-limit-measure) uses independent uniforms and convergence in real $\ell^1$.

**Theorem 6.2.** The [local principle](AffineElliott/LocalTests.lean) and all three arrays are proved. See [model replacement](AffineElliott/LocalReplacement.lean), [strong nonpretentiousness](AffineElliott/LocalElliott.lean) and [centered observations](AffineElliott/LocalObservations.lean). The [paired translates proof](docs/findings.md#paired-translates-for-local-gowers-norms) avoids a mixed-cube tiling. All three unconditional versions are in [ElliottUnconditional](ElliottUnconditional.lean).

**Theorem 7.1.** [GowersInverse](AffineElliott/GowersInverse.lean) proves simultaneous inversion and [detection on a progression](docs/findings.md#detection-on-a-progression) for any fixed Gowers order. [GlobalGowers](AffineElliott/GlobalGowers.lean) proves the global model approximation including the zero convention. Both unconditional versions are in [ElliottUnconditional](ElliottUnconditional.lean).

**Theorem 7.2.** [LocalHeights](AffineElliott/LocalHeights.lean) proves the simultaneous bounds at height $X^{k-1}(X/H)^s$ using [spaced differences](docs/findings.md#local-height-bound-by-spaced-differences). [LocalProfile](AffineElliott/LocalProfile.lean) proves maximal approximation by a periodic weight times a logarithmic phase. The [truncation argument](docs/findings.md#truncation-in-the-maximal-gowers-estimate) works with arbitrarily slowly growing cutoffs. [CubeFactor](AffineElliott/CubeFactor.lean) separates [residues and Lebesgue integrals](docs/findings.md#cube-factorization-by-residue-cells) for varying amplitudes at any fixed period. [HaarTail](AffineElliott/HaarTail.lean) transfers the arithmetic reduction to [complete Haar cubes](docs/findings.md#arithmetic-profile-via-a-second-scale). [TameLog](AffineElliott/TameLog.lean) and [RealMaximal](AffineElliott/RealMaximal.lean) treat [bounded and high frequencies](docs/findings.md#real-maximal-decay-from-fine-integer-grids). [GowersProfile](AffineElliott/GowersProfile.lean) proves the [maximal profile identity](docs/findings.md#assembly-of-the-maximal-profile) in both versions. [Sharpness](AffineElliott/Sharpness.lean) gives [explicit lower bounds](docs/findings.md#sharpness-on-every-block) globally and on every short block. [HaarBandRate](AffineElliott/HaarBandRate.lean) proves the [two quantitative estimates](docs/findings.md#the-two-haar-errors-have-the-same-inverse-cutoff-bound) for the arithmetic factors and the centered row on the full Haar cube.

**Corollary 7.3.** [PolynomialInverse](AffineElliott/PolynomialInverse.lean) proves inversion, detection and simultaneous rational localization of the coefficients with one fixed denominator. See the [weighted Weyl argument](docs/findings.md#polynomial-twists-and-one-fixed-denominator).

**Corollary 7.4.** [PolynomialFactor](AffineElliott/PolynomialFactor.lean) proves the separation of the two suprema at bounded local frequency by [sampling on two grids](docs/findings.md#polynomial-optimization-on-two-grids). [PolynomialProfile](AffineElliott/PolynomialProfile.lean) gives both versions of the maximal profile with [the rational supremum on Haar residues](docs/findings.md#the-rational-supremum-on-haar-residues).

**Theorem 8.1.** With one arbitrary divergent cutoff, [FreeDetection](AffineElliott/FreeDetection.lean) gives a simultaneous fit and a bounded-step progression. [FreePolynomial](AffineElliott/FreePolynomial.lean) also localizes the coefficients with a single denominator. [FreeModel](AffineElliott/FreeModel.lean) and [FreeFormula](AffineElliott/FreeFormula.lean) prove replacement at every order and the uniform integral formula for any qualifying fit. In these statements `k + 1` counts the sites. At a single site `one_free` supplies the entire input in the main library. See the [proof](docs/findings.md#bounded-step-detection-at-the-free-cutoff) and [axiom check](docs/registration-axioms.json).

**Lemma 8.2.** [PrimeCubes](AffineElliott/PrimeCubes.lean) proves the two-prime Gowers reduction, including free exclusion of small primes and a fixed interval containing the common support. The [proof over a cyclic group](docs/findings.md#two-cubes-without-a-prime-field) uses the fixed-prime criterion and keeps the original modulus.

**Lemma 8.3.** [FixedPrimeInverse](AffineElliott/FixedPrimeInverse.lean) proves the interval inverse theorem for disk-valued arrays. The [finite form](docs/findings.md#a-finite-form-of-the-one-site-inverse-theorem) requires the dilation law only on a bounded list of primes congruent to one modulo any prescribed positive integer.

**Proposition 8.4.** [OneSite](AffineElliott/OneSite.lean) gives both bounded-height detection and replacement for every bounded fit at any divergent cutoff. The [proof](docs/findings.md#the-two-conclusions-at-an-unrestricted-site) is uniform in both endpoints and unconditional in the main library.

**Corollary 8.5.** [Neighbors](AffineElliott/Neighbors.lean) proves local cancellation with arbitrarily slow neighbouring cutoffs, including the specialization to a fixed function. The [proof](docs/findings.md#neighbours-with-arbitrarily-slow-cutoffs) gives a deterministic estimate for every random realization.

**Theorem 9.1.** [ClassInverse](AffineElliott/ClassInverse.lean) proves simultaneous inversion and [ParallelClasses](AffineElliott/ParallelClasses.lean) gives heights and all-order replacement for any admissible fits. [MultiObservation](AffineElliott/MultiObservation.lean) proves joint rough-part and Liouville cancellation. These results apply on compact convex bodies with nonempty interior. [MultiFormula](AffineElliott/MultiFormula.lean) proves the full Haar formula by [comparing two lattice scales](docs/findings.md#comparing-two-lattice-scales). [BoxDetection](AffineElliott/BoxDetection.lean) gives a single constant controlling the modulus, correlation and fit costs and permits [a cubical box](docs/findings.md#detection-on-a-box).

**Theorem 10.1.** [LocalArray](AffineElliott/LocalArray.lean) proves [both local estimates](docs/findings.md#local-uniformity-of-the-complex-array), including the supremum over all tests in the given complexity class and all subintervals of a block. The scale ratio can vary in a compact subset of the positive half-line. [LocalMalcev](AffineElliott/LocalMalcev.lean) gives the joint maximum for arbitrary bounded-degree logarithms, in the [coordinates of Lemma 10.2](docs/findings.md#the-same-test-class-on-integer-arguments).

**Lemma 10.2.** [RealTerminal](AffineElliott/RealTerminal.lean) gives the power saving for [real band starts and lengths](docs/findings.md#real-band-starts-and-lengths), with the exact $Zh$ normalization. [MalcevPower](AffineElliott/MalcevPower.lean) gives the power bound for varying bases, lattices and polynomials of bounded degree in logarithmic coordinates. See the [test class](AffineElliott/MalcevTest.lean) and [metric comparison](docs/findings.md#from-malcev-coordinates-to-the-filtered-bound). [TerminalPower](AffineElliott/TerminalPower.lean) proves a [power saving](docs/findings.md#a-power-saving-for-all-filtered-tests) at $T=P^\eta$ for every fixed degree and dimension, including varying noncommutative geometries. [UniformPower](AffineElliott/UniformPower.lean) gives one exponent for all arrays with the specified bounds and a finite version for individual rows. These statements use the filtered rational BCH tests and integer band starts and lengths. The [stretched exponential estimate](docs/findings.md#stretched-exponential-saving-for-the-full-terminal-class) gives a second route with $T=\exp((\log P)^\delta)$ sufficient for the application. The [comparison with the paper](docs/findings.md#a-power-saving-for-all-filtered-tests) distinguishes the coordinate conventions.

**Lemmas 11.1 and 11.2.** [ExteriorMeans](AffineElliott/ExteriorMeans.lean) and [Recovery](AffineElliott/Recovery.lean) prove the two assertions on compact slices of any subsequential limit in §11. [Reordering the proof](docs/findings.md#the-complex-limit-law-after-proposition-21) shows that all the exterior means vanish. One sliding word suffices at every scale.

**Lemma 11.3.** [MarkedLaw](AffineElliott/MarkedLaw.lean) proves the maximal weighted estimate on every sufficiently large integer scale. The [proof by exponential moments](docs/findings.md#the-weighted-local-estimate-from-conditional-centering) gives a finite bound in terms of the approximation mesh. [MarkedMalcev](AffineElliott/MarkedMalcev.lean) also proves integrability of the maximum over Mal’cev tests.

**Theorem 4.1.** The [full formula](AffineElliott/AsymptoticFormula.lean) and [missing-candidate case](AffineElliott/GeneralFits.lean) hold for arbitrary multiplicative sites. The [proof](docs/findings.md#the-full-asymptotic-formula) allows a larger distance bound and handles real endpoints. The arithmetic integral is expressed through the equivalent limit of complete residue averages.

* [Model](AffineElliott/Model.lean) defines the smooth and rough parts with their full valuations, the test family and the target `SimultaneousInverse`.
* [Height](AffineElliott/Height.lean) gives an explicit inverse Vandermonde constant.
* [PrimeBudget](AffineElliott/PrimeBudget.lean) and [Cutoff](AffineElliott/Cutoff.lean) give an elementary, effective replacement for a use of Mertens' theorem.
* [Prefix](AffineElliott/Prefix.lean) uses the terminal half of one large prefix. The scale is uniform in all variable functions.
* [Elliott](AffineElliott/Elliott.lean) proves the implications for real cutoffs and for arbitrary windows of sufficiently large harmonic mass. The latter also allows the other functions and the periodic weight to vary with the window.

**Proposition 2.1.** The [finite criterion](docs/findings.md#a-finite-inverse-criterion-for-a-single-array) detects one twist on a distinguished row using only polylogarithmic prime dilations there and a fixed set of primes elsewhere. [Approximate dilations](docs/findings.md#allowing-errors-in-the-prime-identities) on a finite interval also suffice. [OneArray](AffineElliott/OneArray.lean) proves the full complex array statement with Dirichlet nonvanishing. [MixedArrays](AffineElliott/MixedArrays.lean) allows different rows at the different shifts, a moving lower endpoint and varying bounded periodic weights. The proof uses [a slowly varying multiplier](Chowla/Tuning/Slow.lean) to reduce to real moments. The [unconditional version](ElliottUnconditional.lean) also discharges the zero hypothesis. See the [proof and its dependencies](docs/findings.md#recovery-of-complex-moments).

**First inverse step.** [WeakInverse](AffineElliott/WeakInverse.lean) obtains simultaneous primitive fits for a large correlation of completely multiplicative phases with arbitrary cofactor tests. For every fixed $\varepsilon>0$, one fixed $A$ suffices for conductors at most $(\log X)^A$, heights at most $X^A$ and squared distances at most $\varepsilon\log\log X$. The later arguments bound the parameters and recover the joint frequency relations. See [the estimates](docs/findings.md#first-simultaneous-inverse-step) and [unconditional specialization](ElliottUnconditional.lean).

**Lemma 3.2 and the discrete replacement.** [Subtraction](AffineElliott/Subtraction.lean) and [Missing](AffineElliott/Missing.lean) prove the two cases at the stated exponent. [Replacement](AffineElliott/Replacement.lean) proves the uniform model replacement in §4 for phase inputs. The argument [estimates twists before subtraction](docs/findings.md#twisting-before-subtraction) and uses [a common prime range](docs/findings.md#uniform-subtraction-and-the-phase-replacement-formula). Both the second-case estimate and the replacement have an [unconditional proof](ElliottUnconditional.lean).

**Finite-prime part of §4.** [One divisor expansion](docs/findings.md#one-expansion-for-the-finite-primes) suffices even at conductor primes. [RealReduction](AffineElliott/RealReduction.lean) reduces model separation to [two real-variable estimates](AffineElliott/RealWave.lean). [LogDecay](AffineElliott/LogDecay.lean) proves [uniform decay](docs/findings.md#uniform-decay-of-the-logarithmic-integral). [GridCancellation](AffineElliott/GridCancellation.lean) gives a [van der Corput bound](docs/findings.md#period-multiples-in-van-der-corput-differencing) used in [the short-period sum estimate](AffineElliott/LogShort.lean).

**Lemma 5.1.** [AllConductors](AffineElliott/AllConductors.lean) bounds the conductors from the local lower bounds. [A second use of the phase inverse step](docs/findings.md#a-second-scale-for-the-conductor-bound) gives the result for the limit of complete residue averages. [FiniteMean](AffineElliott/FiniteMean.lean) also treats a common modulus supported at many primes.

**Consequence of Theorem 1.1.** [UniformConductor](AffineElliott/UniformConductor.lean) removes the size restriction on the common modulus in the finite mean argument. It also bounds the total cost of the exceptional primes. [Divergence](AffineElliott/Divergence.lean) gives a [criterion for strong nonpretentiousness](docs/findings.md#a-fixed-twist-and-the-cost-of-exceptional-primes) when a single fixed twist agrees with the function in logarithmic prime density.

**Arithmetic recovery.** [PhaseReduction](AffineElliott/PhaseReduction.lean) reduces the inverse theorem for phases to a precise separation estimate on discrete model sums. [The arithmetic argument](docs/findings.md#arithmetic-recovery-for-phases) bounds all conductors at once from a large finite-prime mean, then recovers the distances using the scalar amplitudes.

**Section 10.** [NativeBlocks](AffineElliott/NativeBlocks.lean) constructs an inverse family and proves the maximal block estimate for complex arrays, assuming Dirichlet nonvanishing to the right of the critical line. The detecting family is independent of the sample length. This composition includes [the final marked estimate](Chowla/Terminal/Proof.lean), [the change of length](Chowla/Ladder/Terminal.lean), [the Mellin estimate](AffineElliott/MellinTransfer.lean) and [integer interval inverse witnesses](THIRD_PARTY/OAI/README.md). See the [argument and its scope](docs/findings.md#sharp-prime-cutoff-in-the-terminal-mellin-estimate).

**Proposition 2.2.** [Sampling](AffineElliott/Sampling.lean) proves the distinguished-site estimate for arbitrary integral shifts and positive slopes. The proof uses the prefix moments at one site and eventual exact dilations at each site. It uses a four-letter comparison with no rounding of the disk. Proposition 2.1 supplies these moments through `ArrayLimit.prefix`.

**Lemma 3.1.** [PrimeSums](AffineElliott/PrimeSums.lean) proves the full prime estimate including the principal integral, saving a logarithm. [The specialization](ElliottUnconditional.lean) removes the zero hypothesis for this lemma. See the [derivation and constants](docs/findings.md) and [credits](NOTICE).

## Check the project

Use the stable release of [Lean 4.37.0](lean-toolchain) and the pinned [manifest](lake-manifest.json). Some imported files retain comments about the release candidate used for the original port. The [port history](NOTICE) explains those comments.

```sh
lake exe cache get
lake build
lake build ElliottChallenge
python3 scripts/check_challenge.py --hash
python3 scripts/grh/port.py
python3 scripts/check_registration.py --check
python3 scripts/check_routes.py --check
python3 scripts/check_replay.py
python3 scripts/audit.py --check
python3 scripts/proof_map.py --check
python3 scripts/check_sources.py
python3 scripts/check_prime_sources.py
python3 scripts/check_halasz.py
python3 scripts/check_malcev.py
```

To inspect just the specification, run [the challenge check](scripts/check_challenge.py) after fetching the Mathlib cache. It builds a copy of the one source in a temporary directory with Lean and the pinned dependencies. The optional `--hash` checks the export byte for byte against [the isolated run](docs/isolated-challenge.json).

A first build of the full dependency graph can take several hours. For the analytic arguments alone use `lake build AffineElliott`. For the comparison proofs use `lake build ElliottSolution`. Only the separate challenge target emits the ten expected placeholder warnings. The [audit](docs/library-axioms.json) covers the named entries of the library. A conditional theorem can have only standard axioms. Its hypotheses must still be read. The source check uses the public Zenodo edition. To verify downloaded copies offline, give `scripts/check_sources.py` the directory containing `elliott.pdf` and `elliott_sources.zip`. The [workflow runs](https://github.com/Vulkin-prog/affine-elliott-lean/actions/workflows/palomar.yml) record the separate Palomar preflight. A successful run is only a prerequisite for submission.

The prime source check can also take a local checkout of [ordinary-chowla](https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d) to check the original and local digests of the vendored proofs. The [array manifest](docs/array-source.json) identifies each adapted file. [NOTICE](NOTICE) records attribution and the scope of changes.

### Provenance and an alternative check of the proof of Dirichlet nonvanishing

The [module port](AffineGRH) contains the 802 files needed by `New.grh` from the readable edition of Levent Alpöge’s proof. See the [notices](NOTICE) and [upstream attribution](scripts/grh/GRH-ATTRIBUTION.md). No statement about Goldbach’s problem is an input to the argument. To reconstruct the vendored files, run `python3 scripts/grh/port.py --source /path/to/binary-goldbach-chowla` using the pinned checkout. It checks both manifests, including the import closure, and compares every file with the result of applying the recorded edits to the original source.

An independent build route uses a separate Lean search path with the original module names.

This route retrieves the pinned sources for the 802-module dependency closure of [New.Main](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/tree/ed8973cdab5372e520a9be0f301d96791eddc615), verifies both source and port hashes, compiles the port, then checks the composition with Lean at trust level zero. It can take several hours on a new machine. Use a fresh build directory when verifying a third-party checkout.

```sh
lake env python3 scripts/grh/build.py --jobs 2
lake env python3 scripts/grh/build.py --jobs 2 --arrays
lake env python3 scripts/grh/build.py --jobs 2 --weak
python3 scripts/grh/check_results.py
```

The last command compares the axiom sets of the 2, 3 and 79 named results in the three runs with the [main build](docs/registration-axioms.json). It checks that the 79 statements and proofs in [the last driver](scripts/grh/WeakInverse.lean.in) have the same source as in [the module](ElliottUnconditional.lean), ignoring blank lines, the printed axiom queries and the extra closing `end` for the public section.

For the last composition the driver links all Mathlib kernel data under a second search root. It omits optional compiled interpreter files for proof modules there to stay within the memory-mapping limit on Linux. It runs Lean at trust level zero, checks the axiom set of each named result and rejects stale dependency objects.

Software under Apache-2.0. The original paper is CC BY 4.0. Formalization and accompanying research notes by OpenAI Codex (GPT-6) at the author’s request.
