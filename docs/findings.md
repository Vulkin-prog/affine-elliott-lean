# Research log

The [proof map](proof-map.md) reports the current scope. Entries below track individual arguments, intermediate bounds and subsequent improvements. The [real-parameter theorem](#real-band-starts-and-lengths) completes the quantitative statement in Lemma 10.2.

## Edition under study

[Zenodo 25210647](https://doi.org/10.5281/zenodo.25210647). The [statement index](concordance.md) fixes the source locations. The program in `scripts/check_sources.py` verified the SHA-256 digest of every file in the release and the 27 indexed TeX spans.

No mathematical correction is inferred from this source check.

## Initial dependency audit

The published abstract explicitly assumes Dirichlet GRH. Theorem 1.1 is a uniform inverse statement for varying multiplicative functions with separate arbitrary tests of their rough parts. Corollary 1.3 is the corrected Elliott conclusion. Proving that implication and proving its input are different tasks.

The principal new analytic obligation is Proposition 2.1 for complex disk-valued triangular arrays. The ordinary Chowla theorem for a single fixed Liouville sequence does not imply that formulation. Proposition 2.2 requires only the resulting shift moments and eventual exact dilations. Missing inputs will be kept explicit at every stage. An external theorem about Dirichlet GRH would address the zero hypothesis only.

## From the inverse theorem to the two Elliott estimates

The proved reduction requires only `InverseAt a b M 1` for the given forms and period. No other hypothesis about primes enters this implication. All occurrences of `InverseAt` remain visible in the theorem statements.

* **Theorem 1.1, height step.** `recover_heights` reconstructs the entire vector of twists. `height_bound` uses one plus the sum of the absolute values of the inverse transposed Vandermonde matrix as an explicit constant depending only on the forms.
* **Reduction to unmarked means.** `parts_mul` and `parts_coprime` show that using the same multiplicative input at both parts returns the original term, even at prime powers. `plain_sum` handles the convention at nonpositive arguments.
* **Choice of scale.** For a prefix mean of modulus greater than $\eta$, choose the least $m$ with $|S_m|>\eta(N+m)/2$. The interval $(\lfloor m/2\rfloor,m]$ has normalized mean greater than $\eta/2$ at scale $Y=m/2>\eta N/4$. See `extract_scale`. This avoids losing a number of intervals that grows with the sample.
* **Simplification of the cutoff step.** Legendre's formula and $N!\le N^N$ yield $\sum_{p\le Y}(\log p)/p\le 2\log Y$ for $Y\ge1$. For $1<Y$ and $Z\le Y^d$ this gives an additive loss at most $4d$ in the squared distance. See `log_prime_budget` and `raise_cutoff`. The constant is coarser than the asymptotic Mertens increment. It suffices because the correlation threshold is fixed.
* **Corollary 1.2.** `varying_real` treats arbitrary fixed periods and real cutoffs. On integer cutoffs `varying` allows the threshold A to vary up to N, testing distance at $A N^{k-1}$. The constants are uniform in the functions and the weight. The positive integer k may even equal one in this implication.
* **Corollary 1.3.** `strong_uniform` uses finiteness at each bounded conductor. `strong_bound` raises the common cutoff to $N^k$, sufficient to cover the twisting height. `corrected_ordinary` uses real endpoints. `abel_window` is an exact complex identity. `log_bound` gives a bound $2+N_0+\varepsilon\sum_{a<n\le b}1/n$ when all ordinary means beyond $N_0$ have modulus at most $\varepsilon$. Thus `corrected_log_uniform` and `corrected_log` allow all other inputs and the weight to vary with the window. They must be held fixed *inside* any one window.

These are proofs of implications. The application does not assume that proving the zero hypothesis would by itself supply the dyadic inverse theorem.

## Lemma 3.1 and a stronger uniform estimate

The proof gives, for $2\le D$ and all real $t$, all moduli $q\ge1$ and any character modulo $q$,

$$
\left|\sum_{p\in J}\chi(p)p^{it}
 - {\bf1}_{\chi=1}\int_a^b\frac{v^{it}}{\log v}\,dv\right|
\le 144012\sqrt D\, \log^3\!\left(4q(1+|t|)(2D+6)\right).
$$

Here $D\le a\le b\le2D$. The set of integer points of $J$ must contain all interior integers and may include either endpoint. The statement includes the empty interval, a singleton, imprimitive characters, and $t=0$. Under $X\ge2$, $D\le X^2$, $q,|t|\le X^A$ and $A\ge0$, the right side is at most $144012(2A+7)^3\sqrt D\,(\log X)^3$. This saves a logarithm over the printed bound. The author may wish to cite the stronger result in a revision.

1. The 21 files in [the source manifest](prime-source.json) are the unmodified dependency closure of Vojdanovski's `Chowla.PrimeTwist.PrimeSum`. See [NOTICE](../NOTICE) for the bridge by Banthia and additional attributions. Bounding the principal contribution in absolute value would not give the required discrepancy.
2. [PrimePole](../AffineElliott/PrimePole.lean) keeps the residue in the translated Perron formula. Its primitive differs from the unit average of the primitive by at most one since the integrand has modulus one. Higher prime powers contribute at most $2\sqrt{x}\log x$. This gives the complex log-weighted prefix bound `sharp_prime_prefix`.
3. [PrimeIntegral](../AffineElliott/PrimeIntegral.lean) and [PrimeCells](../AffineElliott/PrimeCells.lean) subtract the continuous mass in each cell before Abel summation. Freezing $1/\log v$ at the upper endpoint costs at most its drop across the cell. The errors telescope.
4. [PrimeEnds](../AffineElliott/PrimeEnds.lean) and [PrimeInterval](../AffineElliott/PrimeInterval.lean) handle the two endpoint choices with an additive error at most two in the sum and $2/\log 2$ in the integral. [PrimeSums](../AffineElliott/PrimeSums.lean) gives `prime_sums` and packages its assertion as `PrimeSumsStatement`.
5. The default proof uses the explicit half-plane hypothesis in `ErdosGRH.Bridge.Defs`. The [optional application](../scripts/grh/PrimeSums.lean.in) fills precisely that hypothesis with `New.grh`. Lean checked the resulting theorem `prime_sums_unconditional` with no hypothesis about zeros and [only the usual axioms](prime-unconditional.json). The optional verification below also applies it to Proposition 2.1.

## A different finite argument for Proposition 2.2

[Prediction](../AffineElliott/Prediction.lean) proves the following inequality without rounding the disk or taking conditional expectations. Fix $H$ rows and a finite set of sites $p$. Each row $i$ has at most $V$ active queries $d$, each reading $s$ sites $B_{id}$. The sets for a fixed row are disjoint. The sets for different rows may overlap arbitrarily. The observations $S_i$, coefficients $a_{id}$ and letters $f_p$ lie in the closed unit disk.

Choose $\sigma_p$ independently among $1,-1,i,-i$ with probabilities $(1+2\rho\Re(f_p\overline{\sigma_p}))/4$, where $0<\rho\le1/4$. The mean is exactly $\rho f_p$. The query score $T_i=\sum_d a_{id}\prod_{p\in B_{id}}\sigma_p$ thus has expectation $\rho^s\sum_d a_{id}\prod_{p\in B_{id}}f_p$. The expected squared modulus is at most $(1+\rho^{2s}V)$ times the number of active queries in row $i$.

Fix $\tau>0$ and set $K_i=\tau T_i$ if $\tau|T_i|\le1/2$, and zero otherwise. Let $R$ be the density of the tilted sign law relative to the uniform one, and $Z=\prod_i(1+\Re(S_i K_i))$. Then

$$
\tau\Re\sum_i S_i T_i \le 2\tau^2\sum_i |T_i|^2 + \log Z,
\qquad R\log(Z/R)\le Z-R.
$$

Taking expectations and using $\log R\le 2\rho\sum_p|f_p|$ gives an upper bound for $\tau\rho^s\Re\sum_{i,d} S_i a_{id}\prod_{p\in B_{id}}f_p$. The bound is the sum of $2\tau^2(1+\rho^{2s}V)$ times the total number of queries, $2\rho\sum_p|f_p|$, and the **uniform** average of $Z-1$. The uniform average uses no $f_p$.

[PublicData](../AffineElliott/PublicData.lean) proves that this last term averages to $o(X)$ over the starting point when the query design and coefficients depend only on a fixed residue and a bounded number of moving cuts. The proof only uses the $u=0$ instances of the distinct-shift moments with nonnegative shifts. It does not infer independence of disk-valued observations from these moments.

[DivisorBudget](../AffineElliott/DivisorBudget.lean) converts [Vojdanovski's divisor supply](../Chowla/Divisors/Families.lean) to ordinary finite estimates, including an estimate for the discarded multiplicity. The upstream construction uses auxiliary prime tags. The concentration and size conclusions needed for sampling agree with those used in the paper.

### Completion of Proposition 2.2

[The final theorem](../AffineElliott/Sampling.lean) is `distinguished_sampling`. Its inputs are exactly a sequence of scales tending to infinity, a bounded periodic weight of fixed period, disk-valued arrays with eventually exact dilations by each fixed positive integer, and the prefix moments at the distinguished site. The inputs include no prime estimates or hypotheses on zeros. The convention at zero can be enforced by overwriting the zero value. Only positive inputs occur in the correlation for sufficiently large scales.

* Clear all slopes by a common multiple $D=m_j a_j$. With $x=Dn+m_0b_0$ the dilation factors reduce the other sites to shifts $h_j=m_j b_j-m_0b_0$. [Progression](../AffineElliott/Progression.lean) extends the weight by zero, with period $DM$, using Euclidean remainders even for negative intercepts.
* Set $H=Q$, reducing the window length compared with the choice $Q^2$ in the paper. For $i<Q$ the query at $d$ reads positions $(j,i+h_jd)$. Thus $h_j\ne0$ suffices for disjointness at fixed $i$. [Sites](../AffineElliott/Sites.lean) counts their union. [QueryList](../AffineElliott/QueryList.lean) retains two integer cuts per pair $(i,d)$ and the origin. All remaining decision data are periodic.
* [Extraction](../AffineElliott/Extraction.lean) reindexes the rows by a bijection. The discarded terms are estimated by injection into an ordinary prefix at each site, then by a union bound in [SampleLoss](../AffineElliott/SampleLoss.lean). [SampleEstimate](../AffineElliott/SampleEstimate.lean) combines this with the prediction inequality.
* Write $U=\exp((c-\gamma)(\log\log Q)^2)$ and $V=\exp((c+\gamma)(\log\log Q)^2)$ with the constant of the divisor supply. At target error $\eta$ take $\gamma=c/(8s+2)$, $\rho=\exp(-4\gamma(\log\log Q)^2)$, $\tau=\eta/(\rho^s V)$. Then $\rho^{2s}V\ge1$ and eventually $\rho V/U\le\eta^2$. The [normalization](../AffineElliott/SampleNormalize.lean) gives a bound $C_{s,h}\eta X$ with no dependence on $Q$ in $C_{s,h}$. Choose $Q$ first, then take $X$ to infinity. [ShiftSampling](../AffineElliott/ShiftSampling.lean) uses a single rotation of the periodic weight at each scale to control the modulus.

This replaces the conditional entropy argument with a finite calculation on four complex signs. It also shows that one can use just the $u=0$ nonnegative-shift moments throughout Proposition 2.2. The input moments are proved below without calling the complex sampling conclusion recursively.

## Proposition 2.1 and Section 10

### Prime phases and products

[Outer](../AffineElliott/Outer.lean) proves `fixed_action_of_primes`. For Proposition 2.2 it suffices to give an eventual multiplier of modulus one at each fixed prime. Induction over products produces a multiplier at each fixed positive integer. The resulting identity for an integer $d$ need only hold sufficiently far along the sequence, with the threshold depending on $d$. There is no need to specify phases at composite inputs in advance. This also avoids an extra coherence requirement on phases at indices where the signal vanishes.

### The phase of the adjoint

The [array](../Chowla/Levels/Marks.lean) is held fixed within a single application of the length argument. At zero we use zero. The only effect of this convention is to simplify identities on the naturals. [Recurrence](../Chowla/Levels/Recurrence.lean) proves the adjoint identity for the complex harmonic pairing with the first entry linear, and extracts one ordered prime even when that prime divides the cofactor. In the raising step [Adjoint](../Chowla/Raising/Adjoint.lean) computes the off-diagonal pair with the labels exchanged, and [Lowering](../Chowla/Raising/Lowering.lean) sums it, including the diagonal correction. The factor in the lower restriction is $\overline{\omega(p)}$. The upper row uses $\omega(p)$. The common finite net in [Rounding](../Chowla/Raising/Rounding.lean) may be applied after rotation, since the hull is closed under all unit scalars. [Single](../Chowla/Raising/Single.lean) gives the raising estimate for all choices of prime phases with the same budget.

### Uniformity of the change of length

[ArrayScales](../AffineElliott/ArrayScales.lean) derives joint convergence of the scale and signal from the hypotheses of Proposition 2.1. At every fixed order $k$ the terminal argument can spend a factor $\exp((\log\log\log x)^k)$, which is smaller than each fixed positive power of $\log x$ eventually. [The scale filter](../Chowla/Ladder/Array.lean) records these inequalities simultaneously over bounded logarithmic ranges. [Apply](../Chowla/Ladder/Apply.lean) checks $|\log x-\log X|\le (J+10)\log\log X$ at the last depth $J$. This leaves room within the paper's range $O((\log\log X)^2)$.

[BlockTransfer](../AffineElliott/BlockTransfer.lean) proves `blocks_of_marked`, the length argument for an arbitrary sequence of original lengths tending to infinity. The location may range over any fixed multiplicative neighborhood of the reference scale. The remaining hypotheses on the wave family are the finite nets, the approximation of prime-progression averages, and the final marked estimate `Chowla.Ladder.Marked`. The construction below discharges these hypotheses for a suitable detecting family.

## Sharp prime cutoff in the terminal Mellin estimate

This is an alternative to the argument from (planch) through (gram) and the large-values set in §10, lines 220–309 of [blocks.tex](https://zenodo.org/records/25210647). The terminal application needs a family of subpower savings. It does not require the stated intermediate fixed power of $P$. In [array_mellin](../AffineElliott/MellinTransfer.lean) the logarithmic exponent of $Q$, the height exponent, the number of slots and the loss index $k$ are fixed. The family of intervals, their endpoints and the bounded periodic factors can all vary with the array. The frequency is shared.

Let $e_{zp}=\exp(i(\tau+t_z)\log p)$, $|f_p|\le 1$ and $w_z=|b_z|^2$ where $b_z$ is the cofactor polynomial. With $T$ the prime band, [weighted_gram](../Chowla/Mellin/Double.lean) gives

$$
\left(\sum_z w_z\left|\sum_{p\in T} f_p e_{zp}\right|^2\right)^2
\le |T|^2\sum_{z,r} w_z w_r
\left|\sum_{p\in T} e_{zp}\overline{e_{rp}}\right|^2.
$$

Expand once in the two prime variables. Apply Cauchy–Schwarz there, then expand the resulting square in the two grid variables. The phases $\omega(p)\chi(p)$ disappear without a smooth majorant. Only the principal character of modulus one is needed in the prime kernel. After division by reciprocal mass the sharp estimate is at most $10^7Q((1+|t_z-t_r|)^{-1}+U^{-4})$, using the nonvanishing input. Squaring makes the tail summable on the grid. The [finite estimate](../Chowla/Mellin/GridEstimate.lean) combines this with $\sup|b_z|\le 8Y/U^4$ and $\sum_z |b_z|^2\le 10^9 m^2 Y U^2$ for $Y\le m\le2Y$. Here $U=\exp((\log R)^k)$ and $R=\log\log X$. The original finite Fejér localization of the intervals is retained.

The [endpoint calculation](../Chowla/Mellin/Cofactor.lean) uses both sharp prefixes after removing the gcd and the entire ordered prime tuple. The product can have repeated prime factors. The lower endpoint is rounded *before* applying the prefix hypothesis. The new cofactor block $[Y/4,4Y]$ suffices because the localization is on $[X,3X]$. The [period reduction](../Chowla/PeriodicTwists/Bound.lean) costs at most $K^2$. The resulting bound $10^{20}XK^2/U$ gives $X/\mathrm{rate}(X,k)$ for $K\le\mathrm{rate}(X,k)$ upon increasing the loss index in $U$ from $k$ to $k+2$.

## From the terminal estimate to the maximal bound

[Terminal.Proof](../Chowla/Terminal/Proof.lean) completes the reduction to the preceding Mellin estimate. A scene records its own signal. The two prime multipliers in a paired term are retained through the change of variables. They disappear only when taking a norm, since their product has modulus one. All the comparisons and net sizes are uniform over the signal. The argument therefore applies to triangular arrays whose rows have no relation to one another.

[Native](../Chowla/Ladder/Native.lean) chooses the detecting class from the interval inverse theorem, then fixes its complexity before asking for any tolerance in the maximal estimate. The two approximation estimates and the terminal bound apply to the same class. [NativeBlocks](../AffineElliott/NativeBlocks.lean) gives the resulting convergence for any admissible sequence of growing lengths on comparable dyadic intervals. Its only number-theoretic input beyond the array assumptions is Dirichlet nonvanishing to the right of the critical line. The next argument recovers the shift moments.

## Recovery of complex moments

[OneArray](../AffineElliott/OneArray.lean) proves Proposition 2.1, including both signs of each integral shift, the prescribed progression and the choice of conjugation independently at each shift. No fixedness of the rows, phases, or test constants across different arrays is needed beyond the uniform quantifiers of [ArrayControl](../AffineElliott/Outer.lean). Here is the alternative route through §11. It gives two additional useful lemmas.

### A slow change of the prime phases

Let $X_i\to\infty$ and prescribe arbitrary phases $\xi_i(p)$ on primes. [slow_solution](../Chowla/Tuning/Slow.lean) supplies unit functions $z_i(n)$ with $z_i(pn)=\xi_i(p)z_i(n)$, eventually for each fixed prime and all positive $n$. For fixed $j$ and $B>0$,

$$
\sup_{M\le BX_i}\frac1{X_i}\sum_{1\le n\le M}|z_i(n+j)-z_i(n)|\to 0 .
$$

The quantifier on $p$ matters. There is no claim of exact action simultaneously up to the full array cutoff in this construction.

* For a fixed finite set of primes and precision, [uniform](../Chowla/Tuning/Uniform.lean) finds a bounded frequency $t$ for which $p^{it}$ approximates all targets. The bound is uniform in the target vector. To see this, [expand](../Chowla/Tuning/Spectrum.lean) the product of $(e^{it\log p}+\xi(p))^k$. The frequencies are distinct by unique factorization. One coefficient has modulus at least $2^{k|P|}/(k+1)^{|P|}$. [Successive half-period translations](../Chowla/Tuning/Isolate.lean) isolate that coefficient in a bounded interval. If some coordinate misses its target everywhere, the parallelogram identity bounds the product by $2^{k|P|}r^k$ for a fixed $r<1$. Choose $k$ large first.
* [Correct](../Chowla/Tuning/Correction.lean) $n^{it}$ by multiplying it by the product of $(\xi_i(p)/p^{it})^{v_p(n)}$ on the selected primes. On average the accumulated error is bounded by the sum of the individual errors, since $\sum_{n\le M}v_p(n)=v_p(M!)\le M$. The shift error for bounded $t$ tends to zero. A diagonal choice of the finite set and precision gives the claimed simultaneous properties.

### Real moments and a second use of sampling

[Carrier](../AffineElliott/Carrier.lean) takes $\xi_i(p)=\lambda(p)/\omega_i(p)$. Then the real projections of $z_i r_i$ and $-iz_i r_i$ have the ordinary Liouville dilation law at every fixed integer eventually. The proof transports the maximal block estimate *before* applying the recovery argument. [Local](../Chowla/Projection/Local.lean) uses both the original row and its conjugate, freezes the slow multiplier at the beginning of a block and bounds the total variation error using the preceding limit at each fixed length. [Cut](../Chowla/Projection/Cut.lean) handles repeated integer cutoffs by selecting rows in the fibres and filling missing scales with zero.

The real observable may take all values in $[-1,1]$. The amended [finite tests](../Chowla/Law/Rounding.lean) round with an odd map, preserving the sign action. The error of a product is bounded by the sum of the errors of its factors. In the sample dictionary a fixed finite range is allowed before sending the window size to infinity. [Scalar](../Chowla/Waves/Scalar.lean) gives the real correlation identity. For the periodic weights, [Residue](../Chowla/Projection/Residue.lean) uses translates separated by multiples of the period exceeding the diameter of the shifts. Distinct translates give disjoint products, hence orthogonality. This yields the [real prefix estimates](../AffineElliott/RealMoments.lean).

Apply Proposition 2.2 to each real projection with [one extra site](../AffineElliott/Extend.lean) carrying $\overline{z_i(n+1)}$. That site is allowed to coincide with another auxiliary site. [Recombine](../AffineElliott/Recombine.lean) reconstructs $r_i(n)$ with an error bounded by $|z_i(n+1)-z_i(n)|$. Only the real prefix estimates enter this invocation of sampling. [Translation](../AffineElliott/Translate.lean) and [reindexing](../AffineElliott/MixedArrays.lean) then allow distinct integer shifts and even a separate admissible array at every site.

The default theorem assumes Dirichlet nonvanishing. [The optional composition](../scripts/grh/OneArray.lean.in) specializes it using the independent Lean proof of that input. Its [axiom report](arrays-unconditional.json) concerns this composition. No assertion about Theorem 1.1 follows from Proposition 2.1 alone.

## First simultaneous inverse step

[weak_phase_inverse](../AffineElliott/WeakInverse.lean) gives the first box of candidates for **all** sites in a single statement. Fix the forms, period, lower correlation threshold $\delta>0$, $\alpha>0$ and any $\varepsilon>0$. There is an exponent $A\ge1$ such that, for sufficiently large $X$, every large phase correlation with the allowed cutoffs and cofactor weights admits primitive characters and real frequencies satisfying

$$
q_j\le(\log X)^A,\qquad |t_j|\le X^A,\qquad
\mathcal D(f_j,\chi_j n^{it_j};y_j)^2\le \varepsilon\log\log X.
$$

The sites, tests, interval and weight may vary. The proof uses Proposition 2.1 with the explicit zero hypothesis. The [optional composition](../scripts/grh/WeakInverse.lean.in) fills this hypothesis and gives the same statement, with [the standard axiom set](weak-unconditional.json). At this stage the bounds still depend on the scale. A distance that tends to infinity can still be $o(\log\log X)$.

### A finite inverse criterion at one site

Here $U$ is a parameter that can be fixed or growing. [single_inverse](../AffineElliott/SingleInverse.lean) applies for all sufficiently large $U$, $U^8\le\log y$, $\log y/U\le\log N$ and completely multiplicative disk-valued $f$. If the mean of $f(S_y)B(R_y)\chi n^{is}$ on $[1,N]$ has modulus greater than $264/U$, then

$$
\mathcal D(f,\overline\chi n^{i(\tau-s)};y)^2\le 7\log U
\quad\text{for some}\quad |\tau|\le(\log N)^8 .
$$

The proof gives the following changes to §§3 and 5.

* [Harmonic injection](../AffineElliott/Hyperbola.lean). The products $dm$ with $d$ rough up to $N$ and $1\le m\le y$ are pairwise distinct. This bounds the rough harmonic mass by $3\log N/\log y$ for $\log y\ge1$ and $N\ge y$. Insert $\log d$, expand in von Mangoldt weights and use Chebyshev to obtain [a rough count](../AffineElliott/RoughCount.lean) of at most $32N/\log y$ after removing one.
* [Reciprocal bands](../AffineElliott/BandCost.lean). If the nonnegative selected coefficients have every prefix bounded by $Bu$, their reciprocal sum for $\log(N/d)\le R$ is at most $2B(1+R)$. Use $1/d\le 2\lfloor N/d\rfloor/N$ and interchange the integer sums. This avoids rounding a partition into logarithmic bins.
* [First moment](../AffineElliott/SmoothTail.lean). The mean of $\log S_y(n)$ is at most $4\log y$ by counting valuations in $N!$. Adding the mean of $\log(N/n)$ gives an upper bound of $6\log y$ for the mean of $\log(N/R_y(n))$. A wider upper threshold $U\log y$ therefore costs $6/U$, with no Rankin estimate. The lower threshold $\log y/U$ costs at most $128/U$. The [central estimate](../AffineElliott/Central.lean) uses a bound of $130U$ for the reciprocal mass in between. Consequently a smooth prefix of length $v$ with $\log v\ge \log y/U-1$ has mean of modulus greater than $1/U^2$.
* [Halász](../AffineElliott/Halasz.lean). The exact formal result imported from the [OpenAI two-point project](../THIRD_PARTY/OAI/README.md#halász-mean-bound) uses the horizon $(\log v)^8$. Apply it to the function cut off at all primes above $y$. A squared distance of $4\log U$ throughout the horizon contradicts the preceding lower bound. [Extending to y](../AffineElliott/SmoothTest.lean) costs at most $2\log U+O(1)$.

### Missing candidate and separation

[Windows](../AffineElliott/Windows.lean) sets $U=(\log X)^c$ and recovers the entire endpoint window of Proposition 2.1. [Missing](../AffineElliott/Missing.lean) proves the first case of Lemma 3.2 for any $c>0$ with $8c\le\alpha$ and $9c\le\varepsilon$. If no candidate exists in any fixed box eventually, this supplies the moment estimates. [Joint](../AffineElliott/Joint.lean) applies Proposition 2.2 at a chosen site. A contradiction sequence, then a finite maximum over the sites, proves the simultaneous result.

[Separation](../AffineElliott/Separation.lean) uses a common prime range and two disk-valued functions agreeing there. If the combined squared distance is at most $\gamma\log\log X/16$ on a range up to at least $\exp((\log X)^\gamma)$, the lifted characters agree and the heights differ by less than 400. This is a coarser frequency conclusion than the constant one in the paper. It avoids weighted partial summation. On each full dyadic interval the [unweighted GRH bound](../AffineElliott/Repel.lean) saves half the prime count. The nonnegative discrepancy then has at least one quarter of the reciprocal mass. The [last partial interval](../AffineElliott/RepelBand.lean) loses at most three. The common-level argument also covers imprimitive tests.

## Twisting before subtraction

The formal Halász theorem supplies a height of order $(\log X)^8$. Direct partial summation in the last paragraph of §3 would lose this factor and exceed the available saving. The following argument handles all these frequencies in the approximation to the cofactor mean itself.

Write $M_t(x,F)=x^{-1}\sum_{n\le x}F(n)n^{it}$ and $P_t(x)=x^{it}/(1+it)$. Let $V\ge2$, $\log y\ge V^{120}$, $K=V^{60}$ and let $C$ be any function on the positive integers with $|C|\le1$. [cofactor_rate](../AffineElliott/CofactorDrift.lean) gives

$$
|M_t(x,C\circ R_y)-P_t(x)M_0(x',C\circ R_y)|\le 82000/V^{25}
$$

when both logarithms are at least $4K$, their difference in absolute value is at most $K$, and $(3+|t|\log x)\log y\le e^K$. Choosing $V=(\log X)^{\alpha/120}$ admits any fixed power of $\log X$ as the frequency bound in the range needed for subtraction.

1. The [power sum](../AffineElliott/TwistKernel.lean) differs from its integral by at most $3+|t|\log x$. In the [Möbius expansion](../AffineElliott/Moebius.lean) of the smooth indicator the identity $d^{it}P_t(x/d)=P_t(x)$ eliminates the dependence of the main term on $d$.
2. For [smooth means](../AffineElliott/SmoothDrift.lean), keep a common set of divisors with enough room for the integral estimate. The rough reciprocal band estimate controls those discarded at either end. Repeat this argument in the [outer cofactor sum](../AffineElliott/CofactorWindow.lean) with the first moment for the long tail. This gives a simultaneous estimate for changes of scale and frequency.
3. Let $h=f*\mu$ for a completely multiplicative phase $f$. Then $|h(n)|=\prod_{p\mid n}|f(p)-1|$. The [Euler bound](../AffineElliott/EulerCost.lean) follows by majorizing the prefix by the divisor sum of $N!$. If $\sum_{n\le N}|h(n)|/n\le V$ for every $N$, then [the logarithmic moment](../AffineElliott/DiffBand.lean) is at most $16VN$ without the reciprocal weight. Indeed $|h(ap^j)|\le2|h(a)|$ regardless of whether $p\mid a$. Expanding $\log n$ as a divisor sum of von Mangoldt weights and applying Chebyshev suffices. For $f(p)=1$ above $z$, the [reciprocally weighted logarithmic moment](../AffineElliott/DiffTail.lean) is at most $8V\log z$. The latter first moment suffices in place of a second use of Rankin’s trick.
4. Apply these bounds to the two convolutions at the [middle](../AffineElliott/MiddleDrift.lean) and [small](../AffineElliott/LowDrift.lean) primes, centering at $M_0(X,G_2)$. For $\log z\le V^{40}$ the two mass bounds give a residual mean bounded by $86000/V^{19}$ at $|\log x-\log X|\le K/2$. [Restriction to units](../AffineElliott/UnitMask.lean) uses exact dilations at divisors of $b$ and costs at most $1+\log b$. At $1+\log b\le V$ and $|\log x-\log X|\le K/4$ the final bound is $86000/V^{18}$.

These finite estimates do not use GRH. Their hypotheses on the two convolutions and their masses are explicit.

## Uniform subtraction and the phase replacement formula

[Lemma 3.2](../AffineElliott/Subtraction.lean) is proved with the exponents printed in the paper. [The first case](../AffineElliott/Missing.lean) uses $c=\varepsilon/100$, which satisfies $8c\le\alpha$ and $9c\le\varepsilon$. In the second case, take $\kappa=\alpha/1000$, $\varepsilon=\kappa^2$ and $V=(\log X)^{\alpha/120}$. The result holds for **every** fit in a fixed candidate box, uniformly over the endpoints, heights and testing characters of any other fixed box. The constant after normalization is $43000$.

* [FullTwist](../AffineElliott/FullTwist.lean) fills in the conductor primes with one before the archimedean twist. [SiteModel](../AffineElliott/SiteModel.lean) proves the two convolution identities and reconstructs $F-mF^\#$ pointwise on positive integers. The model and the residual both satisfy the exact dilation formula for every $1\le d\le z$.
* [FitMass](../AffineElliott/FitMass.lean) gives the mass bound on each expansion directly from the original distance. At a prime dividing the conductor the numerator of the discrepancy is one. Even the worst squared error between two phases is at most four times this. Thus $|g(p)-1|^2\le4(1-\Re(\omega(p)\overline{\chi(p)p^{it}}))$ at all primes. Use $2\kappa u\le\kappa^2+u^2$ and the Mertens bound $2\log\log X$. The Euler exponent is at most $6\kappa\log\log X$, which fits under $\log V$. This removes a separate conductor-prime estimate in this step.
* [Far](../AffineElliott/Far.lean) localizes both tests to one exception. It only needs equality of the original phase and the model through $z$. On the exception the lifted characters agree and $|s+t_0|\le400+(2\log X)^8$. [Near](../AffineElliott/Near.lean) uses primitivity to identify the product exactly with the unit mask times the remaining oscillation. [DriftScales](../AffineElliott/DriftScales.lean) verifies that the preceding estimates cover this frequency.
* [Replacement](../AffineElliott/Replacement.lean) proves equation (replace) of §4 for completely multiplicative phases, in sequential and uniform forms. A [finite telescoping argument](../AffineElliott/Telescope.lean) needs only the joint moments of one residual at a time and the common dilations at every site. The factors $m_j$ are taken out of the discrete sum exactly.

The [optional composition](../scripts/grh/WeakInverse.lean.in) also checks the second-case estimate and the phase replacement formula with the zero hypothesis discharged. The separation of the discrete model sum into real and finite-prime factors is a further step of Theorem 4.1.

## A second scale for the conductor bound

The [proof of Lemma 5.1](../AffineElliott/AllConductors.lean) uses the first inverse step inside the local problem. It treats every prime and exponent together. It needs the zero hypothesis of Proposition 2.1 in the main build. As above, [the optional proof](../scripts/grh/WeakInverse.lean.in) supplies that hypothesis separately. This changes the proof dependency of the lemma considered on its own. There is no use of Theorem 1.1, the separation formula of §4, the Weil bound or $p$-adic stationary phase in this argument.

**A more general block.** Fix $M$, the forms and $d$. Suppose $q\le Q\le q^d$. At each site take a completely multiplicative phase agreeing away from the primes of $Q$ with some character of level dividing $Q$. At one site let this character be primitive of conductor $q$. All the phases on the primes dividing $Q$ are free. The [finite mean](../AffineElliott/FiniteMean.lean) with any weight of period $M$ and modulus at most one tends uniformly to zero as $q$ grows. In the single-prime application take $Q=q=p^e$. [LocalConductor](../AffineElliott/LocalConductor.lean) uses exactly $\xi^{v_p(n)}\chi(n/p^{v_p(n)})$ on positive inputs. The period of each local residue indicator divides $M$. A fixed bound $T$ for all largest primitive prime powers implies that every global conductor divides $T!$.

**Residue interpretation.** The Lean mean is the limit of uniform residue averages. At precision $J$ the period is $N=M Q^{J+3}$. Evaluate each argument on a positive representative modulo $Q^{J+3}$. The value agrees with the integer phase unless some $p\mid Q$ has $p^{J+2}\mid n$. Indeed, divide by $\gcd(n,Q^{J+2})$. The quotient is then a unit modulo $Q$, and the remaining digit determines the character. This gives the [periodicity assertion](../AffineElliott/Cap.lean). For every complete sample of length a multiple of $N$ in a sufficiently large dyadic range, the normalized error is at most

$$
2k\left(1+\sum_j(2a_j+|b_j|)\right)2^{-J}.
$$

Use [injectivity of the forms](../AffineElliott/L1Joint.lean) and the [finite bound](../AffineElliott/CapTail.lean) $\sum_{p\mid Q}p^{-J-2}\le2^{-J}$. Comparing two caps on a common multiple proves convergence and uniform control. This is the paper’s valuation-cap definition of the profinite mean. No formal identification with a separately constructed Haar measure is required for this formulation.

**Second application.** Choose $J$ large once in terms of the desired error. Use the ordinary integers in $[N,2N)$, a complete sample. For large $q$ one has $Q\le N\le q^{d(J+4)}$. A large mean would give a primitive fit at level $(\log N)^{O(1)}$ and polynomial height by [WeakInverse](../AffineElliott/WeakInverse.lean), now at scale $N$. Yet the original level $q$ already gives a fit at height zero. Its squared distance is at most $2\sum_{p\mid Q}1/p=o(\log\log N)$, uniformly for $Q\le N$, by [splitting at $\log N$](../AffineElliott/ExceptionalPrimes.lean). [WideSeparation](../AffineElliott/WideSeparation.lean) extends the separation proof to polynomial moduli. The product-level character quotient identity holds even on nonunits since both sides vanish. Thus $q$ divides the detected small level, contradicting the polynomial upper bound for $N$ in terms of $q$. [BlockInverse](../AffineElliott/BlockInverse.lean) makes the order of these choices explicit.

## Arithmetic recovery for phases

[PhaseReduction](../AffineElliott/PhaseReduction.lean) isolates a sufficient estimate from §4 as `ModelSeparation`. It asks that a discrete model sum of size $\delta X$ in a fixed box force bounded normalized frequency moments and a finite-prime mean of modulus at least $\delta/4$. The following deductions of §5 are now checked independently of this estimate.

1. [LargeModel](../AffineElliott/LargeModel.lean) gives one box and fits in it, a model sum of size at least $\delta X/2$ before multiplication by the scalar amplitudes, and each amplitude of size at least $\delta/4$. Only the first inverse step and the discrete replacement are used.
2. [FiniteSplit](../AffineElliott/FiniteSplit.lean) isolates a single block $Q=B\prod_j q_j$ containing the period, the slopes, the nonzero pairwise determinants and the conductors. Compare all capped averages on a common multiple and apply the [Chinese remainder theorem](../AffineElliott/IndependentCycles.lean). If the full mean is large, the mean at this block is large. For the largest conductor $q\ge B$, one has $q\le Q\le q^{k+1}$. Thus the preceding second-scale argument bounds every conductor directly.
3. The remaining primes have [distinct simple roots](../AffineElliott/ResidueRoots.lean). With $g_j$ the error phase, the [first-digit approximation](../AffineElliott/FirstDigit.lean) has mean $1+\sum_j(g_j(p)-1)/p$. Its error is at most $2k(1+\sum_j(2a_j+|b_j|))/p^2$. For each $j$ the modulus of the exact factor is at most $\exp(-(1-\Re g_j(p))/p+C/p^2)$ with an [explicit constant](../AffineElliott/PrimeLoss.lean). Summing the loss and restoring the bounded block gives [bounded distance through the split point](../AffineElliott/FiniteInverse.lean). No initial fit or height restriction is needed here.
4. [Amplitude](../AffineElliott/Amplitude.lean) applies the one-variable inverse estimate at constant threshold. The middle phase equals one up to the split point, so separation applied there forces the correcting frequency to have modulus less than 400. [Corrections](../AffineElliott/Corrections.lean) restores the full distance up to the site cutoff and checks stability of all moment inequalities. Both the amplitude and arithmetic hypotheses are needed for the distance conclusion.

The [extra build](../scripts/grh/WeakInverse.lean.in) checks the large-model and correction theorems without a zero hypothesis. The remaining estimate on the discrete model sum concerns oscillation and approximation by periodic functions. General multiplicative inputs also require a further reduction.

## One expansion for the finite primes

[CharExpansion](../AffineElliott/CharExpansion.lean) applies simultaneously to the phase case and the general multiplicative case of §4. Suppose $|P|\le1$ and $P(p^a)=\chi(p^a)$ for $p>z$. Take the Dirichlet convolution $h=P*(\mu\chi)$. Its support is $z$-smooth and $|h(d)|\le\tau(d)$, where $\tau$ counts divisors. One has

$$
P(n)=\sum_{d\mid n}h(d)\chi(n/d).
$$

The identity includes primes dividing the level of $\chi$. The [cut at D](../AffineElliott/CharCut.lean) is exact if $S_z(n)\le D$ and always bounded by $\tau(S_z(n))^2$. Its scalar coefficients have total mass at most $D^2$. Each remaining quotient test has period $dq$, where $q$ is the level.

**Simultaneous estimate.** Put $S_i=S_z(L_i(n))$ and $\theta=1/(4k\sqrt{\log X})$. If any $S_i>D$, then

$$
D^\theta\prod_i\tau(S_i)^2
\le \prod_i\left(\tau(S_i)^2 S_i^\theta\right)
\le \sum_i \tau(S_i)^{2k} S_i^{k\theta}.
$$

This [maximum argument](../AffineElliott/RankinProduct.lean) avoids Hölder's inequality and a separate moment estimate for the extended character. The [moment bound](../AffineElliott/RankinMean.lean) is valid for every integer sample length $N$. Majorize the value at $S_z(n)$ by the sum over all smooth divisors, then count multiples. For $r\log z\le1/4$, $r\ge0$, the [local sum](../AffineElliott/RankinWeight.lean) over positive valuations is at most $C_k/p$ with $C_k=4\sum_{m\ge0}m^{2k}(3/4)^m$. This proves the mean bound $\exp(C_k\sum_{p\le z}1/p)$ for $\tau(S_z(n))^{2k}S_z(n)^r$. Take $r=k\theta$.

[CutScales](../AffineElliott/CutScales.lean) uses the paper's $D=\lfloor\exp((\log X)^{3/4})\rfloor$. The resulting error divided by $X$ is at most $2k(1+\sum_j(2a_j+|b_j|))/\log X$ for sufficiently large $X$. [ResidueApprox](../AffineElliott/ResidueApprox.lean) transfers the same error to the finite-prime mean by using a common multiple of all the periods and a sufficiently fine valuation cap.

**The analytic input.** [ShortTransfer](../AffineElliott/ShortTransfer.lean) asks for an error at most $X/(X^\eta)^2$ against each bounded test of period at most $X^\eta$, for some $\eta>0$. The total coefficient mass and each period are eventually at most $X^\eta$. The input therefore gives the required separation for every fixed box. [RealReduction](../AffineElliott/RealReduction.lean) also checks the inference from a large model sum to a large finite mean and joint resonance using decay of the real integral. The two real-variable estimates are stated explicitly in [RealWave](../AffineElliott/RealWave.lean). Integrals here are over the union of unit cells starting at the integers of the interval.

## Period multiples in van der Corput differencing

The [finite inequality](../AffineElliott/ShiftSquare.lean) permits any positive shift step $W$ and $H$ translates, provided $HW\le X$. For $|f|\le1$ write $S=\sum_{n\in I}f(n)$. If the correlations at all shifts $hW$ with $1\le h\le H$ have modulus at most $E$ on the precise overlaps, then

$$
|S|^2 \le 3X(2X/H+E).
$$

Use zero extension and translate forward on the common integer range from zero to $\lfloor 2X\rfloor$. Every row has sum $S$ exactly, including the two boundary rows. Apply Cauchy–Schwarz, then group the shift pairs into the diagonal and its complement.

For $f(n)=w(n)e^{i\phi(n)}$ take $W$ a multiple of the period $P$. Each difference has weight $|w|^2$ of the same period. Every nonzero shift is between $W$ and $HW$. Thus there is no need to split into progressions or estimate a separate collection of small shifts. [Jets](../AffineElliott/Jets.lean) gives the mean-value argument with both derivative bounds, on the closed span of the exact overlap.

* [PeriodicWave](../AffineElliott/PeriodicWave.lean) uses the discrete primitive of $w$ minus its mean. It is periodic, of modulus at most $2P$. With $|\phi'|\le U$ the sum differs from the mean times the cell integral by at most $4P+|I|(2P+1)U$.
* [Nonstationary](../AffineElliott/Nonstationary.lean) bounds the integral by $2/L+|I|V/L^2$ for $|\phi'|\ge L>0$ and $|\phi''|\le V$. The boundary function is $e^{i\phi}/(i\phi')$. No monotonicity is required.
* [GridCancellation](../AffineElliott/GridCancellation.lean) gives $9X/T$ after $d$ differences when $T\ge1$, $H\ge T^{2^d}$ and the preceding two bounds total at most $9X/T^{2^d}$ for every product of shifts between $W^d$ and $(HW)^d$. The induction replaces $T$ by $T^2$ at each step.
* [SparseCells](../AffineElliott/SparseCells.lean) allows a real exceptional set containing no $k$ points spaced at least $r$ apart. If every subinterval with no exceptional point in its closed cells satisfies a bound $E$, the whole one-bounded sum is at most $k(E+r+2)$. Take the first bad cell, keep the good prefix, discard at most $\lceil r\rceil+1$ cells and repeat on the suffix.

## Uniform decay of the logarithmic integral

[LogDecay](../AffineElliott/LogDecay.lean) proves the implication in equation (unbalanced) of §4 by a direct quantitative estimate, with no individual height bound. Use the sum $B$ of the $k$ absolute normalized moments in [MomentSize](../AffineElliott/MomentSize.lean). Then $B_*\le B\le kB_*$ in the notation of the paper. Let $m=k^2+1$. For $T$ sufficiently large in terms of the forms, $X\ge T^m$ sufficiently large, and $B\ge T^{2m+2}$, the integral over the unit cells has modulus at most $7kX/T$.

1. [LogDerivatives](../AffineElliott/LogDerivatives.lean) computes all derivatives. Divide $x^{d+1}\Phi^{(d+1)}(x)$ by $(-1)^d d!$. This gives $\sum_j t_j(1+\beta_j/x)^{-d-1}$. The [kernel recurrence](../AffineElliott/KernelTaylor.lean) $K_{d+1}=K_d-uK_{d+1}$, with $K_d=(1+u)^{-d}$, gives an error of at most $2^{d+k}|u|^k$ for its expansion through degree $k-1$ on $|u|\le1/2$. The [total error](../AffineElliott/ScaledTaylor.lean) in the resulting polynomial in $X/x$ is $O_{d,a,b}(B/X)$. The modulus of each coefficient is at least the modulus of the corresponding normalized moment.
2. On $[X,3X]$ any $k$ points spaced by $X/T$ give arguments $X/x$ separated by at least $1/(9T)$. [Interpolation](../AffineElliott/Interpolation.lean) uses the Vandermonde determinant and bounds every adjugate entry by $k!$. If the polynomial values have modulus at most $E$, then each coefficient is bounded by $k\cdot k!\cdot E(9T)^{k^2}$. Thus for $B>0$ the [small-derivative set](../AffineElliott/SlopePacking.lean) defined by
   $|\Phi^{(d+1)}(x)|<B/(X^{d+1}T^m)$ cannot contain such a configuration when $T$ is large and $T^m\le X$.
3. The [upper bounds](../AffineElliott/SlopeBounds.lean) are $C_dB/X^{d+1}$ for all orders throughout the interval. Take $d=0$ in the preceding sublevel estimate. On each good subinterval the integral estimate costs at most $4X/T$, and the sparse-cell estimate gives the stated total.

## The inverse theorem for phases

[LogShort](../AffineElliott/LogShort.lean) proves the remaining short-period estimate. The following choices avoid both dyadic sorting by derivative size and a separate argument for very short shifts. The exponents are for convenience and are not optimized.

* For $|t_i|\le X^A$ choose an integer $d>A+1$. Eventually $B\le X^d$ uniformly. Write $m=k^2+1$, $n=2^d$, $g=(n+3)d$, $j=g+2m+n+1$, $N=j+n+3$ and $T=X^{1/N}$. For sufficiently large $X$ consider any period $P\le T$.
* [Low range](../AffineElliott/FrequencyRanges.lean). At $B\le T^j$ the direct periodic approximation costs at most $5X/T^n$ using the first derivative upper bound. This includes $B=0$.
* [High range](../AffineElliott/GridChoice.lean). For $B\ge T^j$ take $H=\lceil T^n\rceil$ and choose the **last positive multiple** $W$ of $P$ for which $B(HW)^d\le T^j X^d$. Such a multiple exists since $B\le X^d$ and $(HP)^d\le T^g$. Then $HW\le X$, and the next multiple is at most $2W$. Consequently for every $W^d\le r\le (HW)^d$,
  $T^{2m+n+1}\le Br/X^d\le T^j$.
* The [two errors](../AffineElliott/GridBudget.lean) after $d$ differences cost at most $5X/T^n$ and $4X/T^n$ on a good interval. The grid bound and the sparse-cell estimate give $12kX/T$ for the sum in the high range. The integral contributes at most $7kX/T$. Taking $\eta=1/(3N)$ proves the required estimate with a single exponent for the period range and the saving.

[PhaseInverse](../AffineElliott/PhaseInverse.lean) composes these results with the discrete replacement and arithmetic recovery. It proves Theorem 1.1 for **all completely multiplicative phases**, with arbitrary admissible cofactor tests and all parameters uniform as in the statement. It also proves the candidate case of Theorem 4.1 for phases at the larger distance threshold. The [optional verification](../scripts/grh/WeakInverse.lean.in) supplies the zero hypothesis and checks both conclusions at trust level zero. This is a claim about those formal statements and their checked dependencies.

## General multiplicative functions and corrected Elliott

[Inverse](../AffineElliott/Inverse.lean) now proves Theorem 1.1 with precisely the quantifiers of `SimultaneousInverse`, as well as Corollaries 1.2 and 1.3. The [proof at the end of the additional build](../scripts/grh/WeakInverse.lean.in) composes each result with the proof of the Dirichlet input. Its [axiom report](weak-unconditional.json) includes both forms of Elliott. All analytic steps between the prime estimate and Elliott are proved in the dependency graph.

### Replacing a probabilistic existence argument by a pointwise bound

For each $p>W$ up to $X$, choose independently either endpoint $u_\pm$ of the chord of the unit circle with midpoint $z=f(p)$. For $z=0$ take the two real signs. At smaller and remaining primes put $u=1$. Use the completely multiplicative extension $\omega$. [UnitChord](../AffineElliott/UnitChord.lean) proves
$$
\Re(u_\pm\overline z)=|z|^2,\qquad
1-\Re(u_\pm\overline v)\le 2(1-\Re(z\overline v))\quad(|v|\le1).
$$
The second inequality follows by adding the two nonnegative left sides. For every realization and $y\le X$ the [squared distance to the original function](../AffineElliott/SignDistance.lean) is therefore at most
$$
2\sum_{p\le y}(1-|f(p)|)/p + 2\sum_{p\le W}1/p .
$$
The same assertion holds against any bounded test $v$ with the first term replaced by $2\mathcal D(f,v;y)^2$. These two deterministic bounds remove the Markov and variance steps in §§5 and 4 respectively.

### Error and uniformity

* [SquareTail](../AffineElliott/SquareTail.lean) counts at most $N/W$ multiples of squares $p^2$ for $p>W$ on $[1,N]$. Outside this set the average at the smooth part of the argument restores the rough part relative to $W$ by [finite independence](../AffineElliott/PrimeSigns.lean).
* [SmallCap](../AffineElliott/SmallCap.lean) retains all small-prime values $f(p^a)$ by using the positive representative of the argument modulo $(W!)^{W+2}$. The cost is at most $2N/2^W$. In total the [error](../AffineElliott/GeneralSite.lean) for a single site is at most $4N/W$. The new period for the joint weight is $M(W!)^{W+2}$.
* At a large correlation every site has large mean modulus on the prefix with $N=\lfloor CX\rfloor$, where $C$ is the fixed bound `formSize`. [Deficit](../AffineElliott/Deficit.lean) uses a completely multiplicative majorant off the exceptional squares. Its values at primes in $(W,y]$ are $|f(p)|$ and at all other primes they are one. The fixed-horizon inverse estimate bounds the prime defect uniformly.
* [IndependentJoint](../AffineElliott/IndependentJoint.lean) passes from prefix errors to all the affine forms by injection. The cost in normalized mean is at most $4kC/W$. [LargeRealization](../AffineElliott/LargeRealization.lean) chooses $W$ once in terms of the forms and $\delta$, then selects one sign vector with correlation at least $\delta/2$ in modulus. The deterministic distance bound already holds at all sites.
* Apply the phase case at the enlarged fixed period. The triangle estimate for disk values includes conductor primes, where the tested character can vanish. It retains all the same heights and moment bounds. The reduction in [Elliott](../AffineElliott/Elliott.lean) then applies with $\alpha=1$.

## The full asymptotic formula

[AsymptoticFormula](../AffineElliott/AsymptoticFormula.lean) proves (formula) for general multiplicative sites and real endpoints. The arithmetic integral is the limit of the periodic residue averages, the equivalent definition given before Theorem 4.1. The [missing-candidate statement](../AffineElliott/GeneralFits.lean) uses the exact search bounds in (choose). No restriction on the choices at other sites is needed there.

* **Improved threshold.** Write $\varepsilon=(\alpha/1000)^2$. For any fixed $e$ with $2e<\varepsilon$ and any $A\ge1$ the candidate case holds with distance squared at most $e\log\log X$, conductor at most $(\log X)^A$ and height at most $X^A$. The paper takes $e=\varepsilon/4$. By the chord bound every sign choice has squared distance at most $2e\log\log X+O_W(1)$, which eventually fits the phase threshold.
* **One mean instead of two independence arguments.** Fix a phase $H$ and $W\le z\le y$. For positive $n,d$ put $u=S_z(n)R_z(d)$. In [GeneralModel](../AffineElliott/GeneralModel.lean) the product of the amplitude and the model at $n$ equals
  $$
    \frac1X\sum_{d\le X} F(u) H(R_z(n))\overline{H(R_z(d))}.
  $$
  This follows by coprimality, $S_y(d)/S_z(d)=S_y(R_z(d))$ and $R_y(u)=R_y(d)$. All powers are retained. Also $S_W(u)=S_W(n)$. Thus the same sign identity as for the observed factor applies to this single sum. A large prime square in $u$ requires one in $n$ or in $d$. The [cost on a prefix](../AffineElliott/SpliceAverage.lean) is at most $6N/W$. The [joint transfer](../AffineElliott/GeneralReplacement.lean) gives the discrete formula by choosing $W$ before $X$.
* **Arithmetic factor.** [StablePowers](../AffineElliott/StablePowers.lean) uses agreement at all powers of each prime outside the level. For $d=\gcd(n,Q^J)$ the quotient $n/d$ is coprime to $Q$ off the excluded high valuations. Consequently it is coprime to $d$ as well. This is why ordinary multiplicativity suffices here. [GeneralArithmetic](../AffineElliott/GeneralArithmetic.lean) proves convergence of the complete residue averages and identifies their value along all sufficiently divisible lengths.
* **Real endpoints.** [WindowIntegral](../AffineElliott/WindowIntegral.lean) bounds the difference between the cell integral and the interval integral by two for any measurable real phase. This costs at most $2/X$ after normalization, even for empty integer windows and either convention at the endpoints.

## Liouville signs and very slow cutoffs

* [LiouvilleDistance](../AffineElliott/LiouvilleDistance.lean) proves (liou) for every $q\le X^A$ and $|t|\le X^A$ with fixed $A\ge0$. This enlarges the polylogarithmic conductor window. The [identification of the sign](../AffineElliott/LiouvilleBand.lean) uses Mathlib's Liouville function. [SignTwist](../AffineElliott/SignTwist.lean) deduces strong nonpretentiousness. Both conclusions have optional proofs discharging the Dirichlet hypothesis.
* **Uniform cosine bound.** Put $H(u)=(3+\sin u)/(1+u)$ for $u\ge0$. Then $0\le H\le4$ and $uH'(u)\le\cos u$. For $0\le u\le1$ use positivity of the cosine, and for $u\ge1$ use $\cos u,\sin u\ge-1$. Thus $H(|t|\log x)$ gives a [lower bound on the primitive increment](../AffineElliott/CosinePrimitive.lean) in the principal case, including $t=0$. On $[D,(1+\eta)D)$ compare with the prime sum using $D\le p<(1+\eta)D$ and the nonnegative summand $1+\Re(\chi(p)p^{it})$. For $D\ge(\log X)^{10}$ the prime sum errors cost at most $\eta$ times the increment of $\log\log x$ after division by $D$. [Telescoping](../AffineElliott/LiouvilleDistance.lean) leaves a bounded endpoint cost, then one takes $\eta$ small.
* **Height governed by the cutoff.** [CutoffInverse](../AffineElliott/CutoffInverse.lean) shows that a smooth sum larger than $v/U^2$ forces $\log v<6U^2\log y$, by the smooth tail bound with the single cofactor one. Thus the inverse estimate at mean threshold $264/U$ only needs heights $(6U^2\log y)^8$ even when the original summation length is arbitrarily large relative to $y$. For fixed $U$ this is eventually at most $y$, which permits a direct appeal to the distance bound at scale $y$.

### One slowly growing cutoff in arithmetic progressions

[SlowMean](../AffineElliott/SlowMean.lean) takes $V=(\log y)^{1/120}$ in the scale estimate. For each fixed $r>0$ the unsigned cofactor means at $X$ and $rX$ differ by at most $82000(\log y)^{-5/24}$ once $y$ is sufficiently large and $X\ge y$. In the frequency condition take the reference argument $y$ and frequency zero. This removes any upper bound on $X$ in terms of $y$.

[SlowClasses](../AffineElliott/SlowClasses.lean) proves (slowap) including the exact factor $1/q$. Multiply the cofactor test by $\lambda(d)$ in the signed case to write the argument in the paper's notation. The proof allows the test to change along any sequence of scales.

1. Center the unsigned observable by its prefix mean at $X$ and leave the signed observable unchanged. Halving keeps both in the disk. The centered arrays retain exact fixed dilations. Their unrestricted sums are negligible by [ParityMean](../AffineElliott/ParityMean.lean).
2. The cutoff-dependent height bound and character separation treat the nonprincipal characters. The constant subtracted from the unsigned observable costs only a bounded [character sum](../AffineElliott/PeriodicError.lean).
3. [Induct on the modulus](../AffineElliott/ClassCharacters.lean). If the residue and modulus share a prime $p$, divide the argument by $p$ and change the prefix parameter to $r/p$. Exact dilation gives a phase times a sum at a smaller modulus. Subtracting all these nonunit classes from the unrestricted sum handles the principal character. Orthogonality gives all unit classes. This avoids an additional inclusion-exclusion argument.
4. A [common grid lemma](../AffineElliott/MomentSlices.lean) now handles both mixed moments and single-site sums. The latter pass to [moving affine windows](../AffineElliott/ClassAffine.lean) with weights of fixed period.

## Separate observations

[Separate](../AffineElliott/Separate.lean) proves the uniform estimate (rough) of Theorem 1.4. Given a positive tolerance, take a common lower bound $Y$ for $X$ and one exceptional cutoff. The exceptional site can itself vary. The remaining sites have $\exp((\log X)^\alpha)\le y_j\le X$. The result is uniform for real intervals with either endpoint convention, varying tests and varying weights of the fixed period.

* The [two sign coefficients](../AffineElliott/Observation.lean) lie in the disk. The signed site absorbs the factor $\lambda(R_y(n))$ into its cofactor input. Finite distributivity expands both products over the same set of sign choices.
* For each choice the [ordinary-range sites](../AffineElliott/FastParity.lean) have all mixed moments for the centered errors. For an unsigned factor the trivial candidate gives exactly its mean, and a signed factor admits no fit in any of the required boxes.
* [OneSlow](../AffineElliott/OneSlow.lean) keeps the exceptional site intact during all these replacements. It needs only the exact fixed dilations. Its last replacement follows from (slowap). This gives the unnormalized formula with the exact sum of the weight. Replacing that sum by the length times the cycle average costs at most $4M+2$.

## Two slow cutoffs and an extended counterexample

[TwoSlow](../AffineElliott/TwoSlow.lean) proves the last assertion of Theorem 1.4 and the larger range given in §6. The functions can be chosen independently of the signs. Write $L=\log N$, $R=\log L$ and $Z=L\sqrt R$. Use the forms $n,n+1$, the interval $[N,2N)$, period one and weight one. For every fixed $\eta,\delta>0$ and all sufficiently large integers $N$, one $t\in[N^{1/4},N^{1/4+\eta}]$ gives both marginal means at most $\delta$ in modulus and joint mean within $\delta$ of one, simultaneously for $1\le y\le Z$. The tests are $d^{it}$ and $d^{-it}$.

**Extension beyond the published range.** [ProductFailure](../AffineElliott/ProductFailure.lean) proves that for each fixed real $A>0$, the *same pair of tests at a given scale* can violate the product law for **every** $1\le y\le L^A$. The discrepancy in (rough) is at least
$$
\frac14\exp(-192\lceil A\rceil).
$$
This deliberately coarse constant is independent of $N$. Both prefix means can still be made arbitrarily small. For $Z<y\le L^A$ the assertion is separation from zero in modulus. The two ranges in this development leave a gap. See the [subsequent work](#related-papers-of-16-december-2026) on global estimates for slower cutoffs. These results require no Dirichlet hypothesis in the default build. The extension is relative to the Zenodo edition. Priority in the literature is a separate question.

### Derivation

1. [SimultaneousApprox](../AffineElliott/SimultaneousApprox.lean) uses $\lceil R^2\rceil$ bins in each prime coordinate up to $Z$. [ReturnScale](../AffineElliott/ReturnScale.lean) uses Chebyshev's upper bound to show the log of the number of boxes is $o(L)$. Thus $|p^{it}-1|\le 2\pi/R^2$ through $Z$. The mesh differs from the one in §6.
2. Write $R_y(m)^{it}=m^{it} S_y(m)^{-it}$. [RoughWaves](../AffineElliott/RoughWaves.lean) proves an unconditional formula for any fixed affine system with polynomial heights and $0\le y\le \exp(L^{1/3})$. The error is $o(N)$ before normalization. The low-prime part agrees at every prime power above the split with the character of level one. This makes the short-period transfer applicable directly. The [residue mean](../AffineElliott/PacketLaw.lean) is exactly the product of the prime means.
3. For the [one-site mean](../AffineElliott/WaveMarginal.lean) a large prefix would give a large dyadic interval of comparable size and hence a bounded height by decay of the real integral. For [the pair](../AffineElliott/NeighborWave.lean) the integral differs from $N$ by at most $|t|$. We may take $\eta\le1/4$.
4. Let $c_p$ be the pair's local mean. The [valuation first moment](../AffineElliott/LocalLoss.lean) gives $|c_p-1|\le C |p^{it}-1|/p$, where $C=2k$ times the fixed upper envelope of the arguments, here $C=24$. The product through $\min(y,Z)$ tends to one, since the reciprocal sum up to $N$ is at most $2R$. For $p>Z$ one has $|c_p|\ge1-2C/p\ge\exp(-4C/p)$ for large $N$. The elementary reciprocal budget gives at most $2\lceil A\rceil$ between $Z$ and $L^A$. Consequently [the remaining product](../AffineElliott/ReturnProduct.lean) has modulus at least $\exp(-8C\lceil A\rceil)$. Allow half for the first product and half again for the two error terms. This argument needs no simultaneous approximation at the extra primes.

### Total variation

[LabelVariation](../AffineElliott/LabelVariation.lean) compares the joint empirical distribution of $R_y(n),R_y(n+1)$ with the product of its **actual** marginals, over every interval with the integer points of $[X,2X]$ up to inclusion of endpoints. The distance is the [supremum over all events](../AffineElliott/EmpiricalTV.lean). For $X\ge4$ and $y\ge1$ the proof gives the lower bound
$$
1-480\frac{\log y}{\log X}-18X^{-4/5}.
$$
It therefore tends to one for every $\log y=o(\log X)$, including the example of §6. The argument also gives unique reconstruction from both labels when they exceed $X^{9/10}$. For the probability estimate alone, an upper bound on the size of the image suffices, so the reconstruction step can be omitted.

## Ordered prime factors and the limit measure

[PrimeLists](../AffineElliott/PrimeLists.lean) defines the prime factors with full multiplicity, decreasing rearrangement and zero padding as elements of real $\ell^1(\mathbb N)$. The exact distance on removing all prime factors at most $y$ is $\log S_y(n)/\log X$. The exact distance for changing the normalization to the intrinsic one is $|1-\log n/\log X|$ for $n>1$.

[MassInsert](../AffineElliott/MassInsert.lean) proves a contraction for the merge of a new mass with a sequence. At each coordinate a comparison sends the larger entry to the output and carries the smaller one. The discrepancy of the two outputs and the two carries is at most the input discrepancy. Summing telescopes. [RankedLists](../AffineElliott/RankedLists.lean) identifies this operation with sorted insertion for nonnegative lists.

[PDLaw](../AffineElliott/PDLaw.lean) constructs the probability measure on $\ell^1$ from the infinite product of uniform measures. [PDPartition](../AffineElliott/PDPartition.lean) identifies the finite terms as the decreasing rearrangements of $U_i\prod_{j<i}(1-U_j)$. These [converge in norm](../AffineElliott/Stick.lean) for every sequence of breaks. Independence of the first break from the shifted sequence gives the distributional recursion. The expected missing mass equals half itself, so the limit has norm one almost surely. These statements require no input theorem on prime-factor statistics.

### One uniform integer

[Billingsley](../AffineElliott/Billingsley.lean) proves the required one-site convergence directly. For every real $X\ge1$ and every $K$-Lipschitz test $f$ on $\ell^1$,
$$
\left|\frac1{\lfloor X\rfloor}\sum_{1\le n\le X} f(\mathcal L_X(n))-\int f\,d\mathrm{PD}(1)\right|
\le \frac{64K}{\sqrt{1+\log X}}.
$$
The denominator in $\mathcal L_X$ is $\log X$. At $X=1$ the list is zero. The estimate is sufficient here. The coupling estimate cited from Haddad and Koukoulopoulos in the paper gives a better rate and is not required by this proof.

* Center the test at zero. Set $L=\log X$ and $u_p=\log p/L$. In the sum multiplied by $L$, give each integer weight $\sum_{p\mid n}\log p$ instead. [LogDivisors](../AffineElliott/LogDivisors.lean) bounds the total missing weight by $11\lfloor X\rfloor$ using the first Mertens estimate and Chebyshev. Dividing out $p$ inserts $u_p$ and scales the remaining list by $1-u_p$. [PrimeRecursion](../AffineElliott/PrimeRecursion.lean) bounds the total error, including the rounding at $X/p$, by $14K$ after averaging.
* [PrimeMesh](../AffineElliott/PrimeMesh.lean) divides $[0,1]$ into consecutive intervals of lengths $(\log p/p)/W$ with $W=\sum_{p\le X}\log p/p$. Each point in the interval of $p$ is at distance at most $17/W$ from $u_p$. This gives the [quadrature estimate](../AffineElliott/PrimeQuadrature.lean) for the PD recursion, with error at most $42K$.
* The Lipschitz constant after insertion at $u$ is at most $K(1-u)$. In [PrimeDiscount](../AffineElliott/PrimeDiscount.lean), weighting the induction error by $\sqrt{1+L}$ costs at most $\sqrt{1-u}\le 1-u/2$. For $L\ge256$ the prime sum of this last majorant is at most $7L/8$. The resulting slack absorbs the two errors. For smaller $L$ the bound follows from the unit ball support.

The arithmetic inputs are proved in the existing dependencies. No Billingsley, coupling or Poisson–Dirichlet limit theorem is assumed.

### Joint convergence in Corollary 6.1

[JointBillingsley](../AffineElliott/JointBillingsley.lean) proves weak convergence of probability measures, including within every fixed residue class and with either endpoint convention. The coordinates are pairs of an entire $\ell^1$ list and a real sign. [SignedLaw](../AffineElliott/SignedLaw.lean) defines the target as the $k$-fold product of PD(1) times the probability measure assigning mass $1/2$ to each of $-1$ and $1$. The signs of [the actual samples](../AffineElliott/ListMarginal.lean) coincide with Liouville on every positive input. [ResidueSamples](../AffineElliott/ResidueSamples.lean) uses exact sample counts. Each class is eventually nonempty, including nonunit classes.

* Set $y=\exp(\sqrt{\log X})$. For every $C\ge1$ and $\log X\ge1$ the [total distance](../AffineElliott/ListTruncation.lean) from the intrinsic list to the truncated list with common denominator, over positive integers through $CX$, is at most $CX(6+\log C)/\sqrt{\log X}$. Injectivity transfers this cost to each form. [ListJoint](../AffineElliott/ListJoint.lean) gives the limit of products of tests against any fixed periodic weight.
* [ProductCriterion](../AffineElliott/ProductCriterion.lean) justifies passage from product tests to weak convergence for finite products of complete separable metric spaces. Given an open set, first approximate its limiting probability from inside by a compact set. Cover that compact set with finitely many smaller balls whose doubled balls lie in the open set. Each ball has a [product of Lipschitz cutoffs](../AffineElliott/CylinderTests.lean) equal to one on the ball and zero off the doubled ball. Subtract the product of the complements from one. The resulting function lies between the two indicators and its integral converges by finite expansion. The open-set criterion now applies. In particular no finite cutoff on list length or auxiliary tightness assumption is required.

### The Dickman law and the four-sign example

[The largest stick](../AffineElliott/LargestStick.lean) has an atomless distribution. For $t>0$ put $\rho(t)=\Pr(tZ\le1)$, where $Z$ is the first coordinate of PD(1). The [stick recursion](../AffineElliott/DickmanIntegral.lean) gives $Z\stackrel{d}{=}\max(U,(1-U)Z')$ with $Z'$ an independent copy of $Z$. For $t\ge1$ integration over $0\le U\le1/t$ gives
$$
t\rho(t)=\int_{t-1}^t\rho(s)\,ds .
$$
This proves continuity and then [the delay equation](../AffineElliott/Dickman.lean) $t\rho'(t)=-\rho(t-1)$. The proof includes uniqueness by induction over unit intervals and $\rho(t)=1-\log t$ on $[1,2]$. It can replace the differentiation of multiple integrals in §6. At zero, use $Z\ge U$ almost surely.

[LargestFactor](../AffineElliott/LargestFactor.lean) identifies the leading coordinate and proves the equivalence with the strict intrinsic prime threshold. [PrimeSelections](../AffineElliott/PrimeSelections.lean) handles all finite systems, all sign prescriptions and all thresholds simultaneously in any fixed residue class. The boundary has zero limiting probability. One may omit a prime restriction by setting its threshold to zero.

[FourSigns](../AffineElliott/FourSigns.lean) specializes to $3n$ through $3n+3$ and gives $(\log 2)^3/16$ at the three square-root thresholds. [FourWindows](../AffineElliott/FourWindows.lean) includes the ordinary prefix and any moving harmonic window of divergent mass. The [transfer](../AffineElliott/DyadDensity.lean) is general for events with a limiting dyadic frequency.

[TopOrder](../AffineElliott/TopOrder.lean) proves that every strict ordering of the leading masses has probability $1/k!$. Independent atomless coordinates make the tie sets null, and permutation symmetry gives the equal masses. A potential normalization issue is that ordering the intrinsic ratios need not order the unnormalized primes at any given finite sample. [CommonDenominator](../AffineElliott/CommonDenominator.lean) proves a uniform distance bound $(\log 2+\log C)/\log X$ for all large $X$, with $C$ the fixed form-size envelope. [PrimeOrder](../AffineElliott/PrimeOrder.lean) then proves the claimed result for the primes themselves, including in every fixed residue class. The same module gives the marginal Dickman distribution for the intrinsic logarithmic ratio.

### Paired translates for local Gowers norms

[LocalGowers](../AffineElliott/LocalGowers.lean) gives a shorter route to the maximal step in Theorem 6.2. It only uses the square-mean inequality and a cyclic embedding, with the integer cube count in the denominator. For finite nonempty $B$, take arbitrary nonnegative shifts $v_j(i)$ for $i\in B$. Define $P_0(f,x)=f(x)$ and
$$
P_{j+1}(f,x)=\mathbb E_{i,l\in B} P_j\big(f(\cdot+v_j(i))\overline{f(\cdot+v_j(l))},x\big).
$$
The real part is nonnegative in every positive order. On a finite abelian group, $U^s(f)^{2^s}\le\mathbb E_x\Re P_s(f,x)$. In order one the right side is the mean square of a translated average. Taking multiplicative derivatives commutes with the paired translate operation, which gives the induction.

For $J=[a,a+m)$, $|f|\le L$ and $R=\sum_{j<s}\max_i v_j(i)$, the resulting estimate is
$$
[3(s+1)]^{-(s+1)}m\|f\|_{U^s(J)}^{2^s}
\ \le\ \sum_{x\in J}\Re P_s(f,x)+2R L^{2^s}.
$$
Zero extend in the cyclic group of order $3m$. Only two strips of width at most $R$ at the right ends of the interval and its complement can contribute an error. The same nonnegative function majorizes all the interval tests after averaging. This avoids the mixed-cube partition and the counting of lists of blocks in the proof of Theorem 6.2. The embedding and exact integer-to-cyclic comparison use the OpenAI progressions library.

[MaximalBlocks](../AffineElliott/MaximalBlocks.lean) proves the following finite covering inequality. If each $x$ in a finite set $S$ is within $C|J|$ of some interval $J\subset I$ where a nonnegative function $p$ averages at least $\mu$, then
$$
\mu |S|\le 2(\lceil C\rceil+2)\sum_{t\in I}p(t).
$$
Indeed choose a longest witness and remove the entire band covering the points whose witnesses intersect it. Recur on disjoint remaining witnesses. [LocalLimit](../AffineElliott/LocalLimit.lean) uses this counting estimate directly with a threshold split. It handles empty families, arbitrary divergent minimum lengths and a fixed additive boundary cost. This dispenses with an appeal to an infinite discrete maximal theorem.

[SeparatedMoments](../AffineElliott/SeparatedMoments.lean) and [LocalUniformity](../AffineElliott/LocalUniformity.lean) give a deterministic choice of shifts in the preceding estimate. For an initial separation $D$, take $h$ choices $0,\ldots,h-1$ with spacing $D$, then $Dh$, then $Dh^2$, increasing from the outermost pair inward. Two different digits preserve separation after expanding the pair. At each step the diagonal has weight exactly $1/h$. If every separated complex moment vanishes, the sum over starts of the real part of the paired box is at most
$$
(\delta+2s L^{2^s}/h)X
$$
for every fixed $h,\delta>0$ and large enough $X$. In fact the proof only uses moments of order $2^s$. Take $h$ large first. The width is then fixed independently of $X$. The covering inequality yields the entire maximal Gowers conclusion under separated moments. No density estimate for nearly degenerate integer cubes is needed.

### Subexponential word tests

[WordFamily](../AffineElliott/WordFamily.lean) spells out the max-norm nets, closure under contiguous subwords and the empty supremum. The sliding window inequality has error $6h/m$ for arrays bounded by two, including the case $h>m$.

[SeparatedExponential](../AffineElliott/SeparatedExponential.lean) replaces the auxiliary sign draws by the chord inequality $\exp(tu)\le\cosh t+u\sinh t$ for $|u|\le1$. Multiply over separated sites and expand. Every nonconstant term has vanishing mean by expansion in conjugated and unconjugated coordinates. This also works for arbitrary complex disk coefficients.

For words of length $Dm$ divide the positions into $D$ residue classes. [WordNetBound](../AffineElliott/WordNetBound.lean) uses four quarter turns of each class sum for each net point. For a $\delta$-net with at most $\exp(m\delta^2/4)$ centers, the [sum over starting points](../AffineElliott/LocalTests.lean) is bounded for large $X$ by
$$
X\big(12\delta+24D\exp(-m\delta^2/4)\big).
$$
Fix $\delta$ first and then choose $m$ large. The entropy hypothesis supplies the net. The sliding window inequality and the same covering argument finish the word estimate. The theorem `local_of_separated` uses a single supremum of the sum of both tests, with the interval chosen separately at each starting point.

### Application to corrected Elliott

[SpreadForms](../AffineElliott/SpreadForms.lean) handles any finite family of translates and conjugations. A common gap larger than all differences of translation parameters makes the expanded system nonproportional. The new periodic weight has the same period. [LocalElliott](../AffineElliott/LocalElliott.lean) applies the strong prefix bound at both ends of the closed dyadic interval, including integral endpoints. Inversion of the character and negation of the height give the required strong hypothesis also at a conjugated copy. This proves Theorem 6.2 for its second array, with all other functions and the periodic weights allowed to vary along the sequence. The additional build checks `local_elliott_unconditional`.

[CenteredRows](../AffineElliott/CenteredRows.lean) expands a product of differences with one Boolean choice per translate. A common main term cancels because the signed sum over choices is zero. Keeping constant observations at omitted sites leaves the period unchanged. Their true mean with the paper's normalization is $\lfloor X\rfloor/X$. The module bounds the resulting total error by twice the number of expanded sites before division by $X$.

[LocalObservations](../AffineElliott/LocalObservations.lean) applies this argument to Theorem 1.4 with every threshold in range. This proves the third array of Theorem 6.2 with varying observations, cutoffs and periodic weights. The additional build checks `local_observations_unconditional`.

### Local replacement, completing Theorem 6.2

[ModelChoice](../AffineElliott/ModelChoice.lean) conjugates the entire marked site, including the rough test, the primitive character and the full twist which fills in conductor primes. Negating the height preserves the fixed box and the squared distance.

[FreezeSite](../AffineElliott/FreezeSite.lean) keeps the original cutoff $y$ and chooses
$$
f^\#(n)= f(S_z(n))H(R_z(n)),\qquad B^\#(u)=H(u).
$$
The proof that the same candidate is admissible works for **any** conductor. The distance charge is unchanged at primes through $z$. Above $z$ it vanishes at primes coprime to the conductor. At a prime dividing the conductor both the old and the new charge are $1/p$ because the Dirichlet twist is zero. The argument that all conductor primes eventually lie below $z$ is thus unnecessary at this step.

For positive $n$, the frozen site has value $f^\#(n)$. After model replacement, each splice contributes exactly $f^\#(n)$ and the result is $\lfloor X\rfloor f^\#(n)/X$. Retain the prefactor $m_j$ outside the replacement. This gives a common model for every choice in the product of differences up to the previously bounded rounding error.

[LocalReplacement](../AffineElliott/LocalReplacement.lean) proves the first array in Theorem 6.2. All three conclusions are formulated along arbitrary real scales $X_i\to\infty$ and arbitrary integer minimum lengths $H_i\to\infty$, with no relation required between their rates. The order is written as $d+1$ with $d\ge0$. The definition of the local supremum uses precisely the closed dyadic sample, both distance endpoints and the empty-family convention. The additional build checks `local_replacement_unconditional`.

### Preliminary local height bound

[LocalCapture](../AffineElliott/LocalCapture.lean) proves the first stage of Theorem 7.2. For fixed data and positive lower threshold, there is a common $B$ such that every large local Gowers signal at $X,H\ge B$ gives primitive characters of conductor at most $B$, squared distances at most $B$ and heights at most $X^B$. Suppose this fails along a sequence of increasing $B$. For each fixed system of separated translates, Theorem 1.1 on the expanded forms forces its moment to vanish. Indeed the polynomial bound for that fixed system eventually fits inside the growing box. The local cancellation principle then contradicts the initial lower bound. This argument does not yet give the sharp joint height scale.

### Large primes and a capped period

[PrimeBand](../AffineElliott/PrimeBand.lean) estimates the full prime-power model by its capped part through $W$ and a product of single divisibility tests above $W$. Only the multiples of $p^2$ can incur a digit error. The [Chinese remainder calculation](../AffineElliott/BandCycle.lean) averages these tests independently of the low period $M(W!)^{J+3}$.

For $W<p\le z$, put $u_{jp}=f_j(p)\overline{H_j(p)}$. At a prime with distinct roots the shared digit mean is $1+\sum_j(u_{jp}-1)/p$. [DigitSeparation](../AffineElliott/DigitSeparation.lean) compares this with $\prod_j(1+(u_{jp}-1)/p)$ at cost at most $4k^2/p^2$. Allowing vanishing $u_{jp}$ causes no difficulty. Take $W$ above the conductors, the period, the slopes and all absolute nonzero determinants. If $F$ denotes the form-size bound from [L1Joint](../AffineElliott/L1Joint.lean), [ArithmeticBand](../AffineElliott/ArithmeticBand.lean) proves
$$
\left|\int P-\operatorname{capMean}_{W,J}\prod_{j,W<p\le z}\left(1+\frac{u_{jp}-1}{p}\right)\right|
\le\frac{2kF}{2^J}+\frac{2kF+4k^2}{W}.
$$
The integral denotes the complete-residue limit. This replaces the high-prime mean in the approximation by a product of **individual** means. It is especially useful when comparing two systems of translated forms sharing the same low primes.

### Truncation in the maximal Gowers estimate

[ModelBand](../AffineElliott/ModelBand.lean) and [BandSwitch](../AffineElliott/BandSwitch.lean) give a sequential form of the arithmetic reduction in §7. Let $W\to\infty$ be **any** integer cutoff with $\max_j q_j\le W\le z$. Put
$$
a'=\prod_{j,W<p\le z}(1+(u_{jp}-1)/p).
$$
Replace the arithmetic part above $W$ by $a'$, keeping the low primes and the archimedean phase. The difference of the two models is small in the maximal local Gowers estimate. The proof first fixes a finite set of separated translates. Its nonzero determinants are fixed integers, so every sufficiently large $W$ excludes all collisions above $W$ simultaneously. In the expansion of a product of differences, freeze each reduced site at $W$ and put its individual scalar outside the sum. The arithmetic approximation then gives the same main term for all choices, including after conjugation. The paired translates principle finishes the proof. This bypasses the collision count over growing sets of shifts in the published argument. The conclusion is qualitative and does not assert the intermediate fixed-$W$ rate.

[CappedRow](../AffineElliott/CappedRow.lean) bounds the additional total absolute error from capping through $W$ at level $J$ by $2kFX/2^J$. [LocalMass](../AffineElliott/LocalMass.lean) converts this estimate to a maximal one via zero steps in the paired translates inequality. [LocalProfile](../AffineElliott/LocalProfile.lean) combines the two steps. Thus at any divergent $J$ the periodic times logarithmic approximation holds for the model, and also for the original array when the distance test holds. The period $M(W!)^{J+3}$ may exceed the length of the sample in this approximation. Later uses of periodic averaging will require a suitable choice of the two cutoffs.

In this result $a'$ is the product of the first-digit means, which suffices with a divergent cutoff. It need not equal the exact high-prime mean at fixed $W$. The proof covers general multiplicative inputs. It does not impose complete multiplicativity or exclude zeros. The additional build checks `local_periodic_reduction_unconditional`.

### Local height bound by spaced differences

[LocalHeights](../AffineElliott/LocalHeights.lean) proves the inverse implication of Theorem 7.2, including all the simultaneous moment constraints, bounded conductors and distances and the individual bound $K X^{k-1}(X/H)^s$. The proof of this implication yields a simplification for the revision.

Write $B$ for the sum of the $k$ normalized absolute moments, equivalent to $B_*$ up to the fixed factor $k$. Take a large fixed integer $h$ and $\ell=\lfloor H/(2h^2)\rfloor$. In every direction, take two independent translates drawn uniformly from $0,\ell,\ldots,(h-1)\ell$. A coincidence contributes at most $2X/h$ to the averaged sum. For distinct translates the mean value theorem costs at least one factor $\ell$ in the derivative lower bound. [PairedJet](../AffineElliott/PairedJet.lean) proves the precise operation on a good interval trimmed on the right by $h\ell$. The derivative scale changes from $B$ to $B|u-v|/X$ for shifts $u,v$.

Choose a derivative order $d$ above the fixed polynomial height exponent plus one. Use the sparse exceptional set for the **original** logarithmic phase at order $d+s+1$. On each remaining interval, after $s$ differences the scale is between $B(\ell/X)^s$ and $B$. The grid estimate from §4 gives cancellation once the first quantity exceeds the fixed grid threshold. [SpacedBoxes](../AffineElliott/SpacedBoxes.lean) bounds the sum of the nonnegative paired averages by
$$
 k(12+3s)X/h
$$
under the explicit hypotheses of `log_high_boxes`. [LocalOscillation](../AffineElliott/LocalOscillation.lean) takes the local supremum directly. If $B(H/X)^s$ diverges, the maximal Gowers average for a periodic weight of any fixed period times the phase tends to zero. The grid size is fixed before sending $X,H$ to infinity.

[ProfileSelection](../AffineElliott/ProfileSelection.lean) chooses the period to grow sufficiently slowly, then uses the arithmetic reduction for that sequence. This proves the height implication without estimating poles of rational functions with moving vertices. It also avoids a low/high split according to the size of the differenced phase relative to $X^{1/2}$. The continuous cube identity and the examples of sharpness are separate questions. The additional build checks `local_inverse_unconditional`.

### Detection on a progression

[GowersInverse](../AffineElliott/GowersInverse.lean) proves Theorem 7.1 with one common bound for resonance, approximation by primitive characters, the progression step and the reciprocal correlation threshold. [GlobalGowers](../AffineElliott/GlobalGowers.lean) proves the final approximation with the zero convention. Both statements quantify uniformly over the coefficient functions, cutoffs, cofactor tests and periodic weight.

The full dyad is admissible at every point. Applying the local bound with $H=|J_X|$ gives bounded real moments. By [PhaseWindow](../AffineElliott/PhaseWindow.lean), these give an interval where the cell integral has modulus at least $\eta X$ for a fixed $\eta>0$. If the progression conclusion fails along an increasing sequence of bounds, sums against any further fixed-period weight are $o(X)$ on every subinterval by splitting into residue classes. The formula on that interval forces the arithmetic coefficient, including the amplitudes, to tend to zero for each such period.

Here is a way to finish without a full cube calculation at fixed $W$. Test by the conjugate of the capped low-prime row $U_0$, including its periodic weight. Write $P=M(W!)^{J+3}$ and $R=P(W!)^{J+3}$. The arithmetic bound works with a period larger than $W$ provided that every prime divisor is at most $W$, so it applies at period $P$. The new capped row is exactly $|U_0|^2$ at all positive arguments. With $G$ the tested main coefficient and $V$ the capped model, [CapProjection](../AffineElliott/CapProjection.lean) proves the estimate
$$
\sum_{n\in J_X}|V(n)|^{2^s}
\le 4R+2X\left(|G|+\frac{2kF}{2^J}+\frac{2kF+4k^2}{W}\right).
$$
For each fixed large $W=J$ the term $4R/X+2|G|$ tends to zero. [NoProgression](../AffineElliott/NoProgression.lean) selects $W$ tending to infinity slowly enough that this remains true. The global Gowers norm of $V$ then vanishes by the zero-step inequality. The maximal approximation gives the same conclusion for the original array, a contradiction.

The additional build checks `gowers_inverse_unconditional` and `global_model_unconditional`.

### Polynomial twists and one fixed denominator

[PolynomialInverse](../AffineElliott/PolynomialInverse.lean) proves Corollary 7.3. All real polynomials of bounded degree are allowed, including constants. The convention in [PolyPhase](../AffineElliott/PolyPhase.lean) is $e(t)=\exp(2\pi i t)$. The cancellation of the polynomial on supported integer cubes is exact. [PolyCut](../AffineElliott/PolyCut.lean) then applies the cyclic interval cutoff estimate from the vendored OpenAI library. It suffices here to have a positive threshold depending on the degree and the input signal.

[WeylInverse](../AffineElliott/WeylInverse.lean) proves a weighted form of the rational approximation lemma. The amplitude can be a product of a disk-valued periodic weight of fixed period and a disk-valued function with Lipschitz constant at most $L/X$ on the summation interval. The denominator depends only on the period, the degree, $L$ and the signal threshold. The fixed-denominator form of the conclusion is equivalent, after changing constants, to the form in the paper. A common multiple of all eligible denominators works, by the triangle inequality for distance to the integers.

Here is a variant of the induction. Given a large sum and a fixed sufficiently large integer $H$, use the shift grid $n,2n,\ldots,Hn$ **for each** $1\le n\le X/H$. Some $r\le H$ gives a large first difference at shift $rn$. The new Lipschitz constant is at most $2L/X$ and the period is unchanged. By induction the degree-$d$ coefficient in the difference of a degree-$(d+1)$ polynomial satisfies
$$
 \|q(d+1)rn\gamma_{d+1}\|_{\mathbb R/\mathbb Z}\le C/X^d.
$$
Multiplication by $H!/r$ gives one estimate for all consecutive multiples of $H!q(d+1)\gamma_{d+1}$. An error below $1/4$ prevents a change of nearest integer after subtracting the corresponding multiple of the first nearest integer. [TurnDistance](../AffineElliott/TurnDistance.lean) thus gains the final factor $1/X$. Split the leading monomial into a periodic phase and a slowly varying phase and apply induction once more. This avoids selecting two dense subsets of steps and uses no Fourier expansion of the weight.

The reduction to the weighted estimate uses [twist_capture](../AffineElliott/PolynomialInverse.lean). If no fixed cutoff works uniformly, take counterexamples with the cutoff diverging and apply maximal approximation at that sequence of cutoffs. The additional build checks `polynomial_inverse_unconditional`.

### Cube factorization by residue cells

[CandidateSeparation](../AffineElliott/CandidateSeparation.lean) handles the discrete side of the missing-candidate and escaping-conductor cases in Theorem 7.2. Extend the prime values of the original disk-valued function completely multiplicatively for the separation test alone. Both distances are unchanged. Separation and primitivity force agreement of the two characters, even when the candidates have different fixed boxes.

[CubeFactor](../AffineElliott/CubeFactor.lean) proves a version of the local cell estimate for varying amplitudes. Write $s=d+1$ and $D=2^s$. For a fixed period $q$, with arbitrary starting points $a_i$, let
$$
 V_i(a_i+n)=U_i(a_i+n)F_i(n/m_i),\qquad 0\le n<m_i,\qquad m_i\to\infty .
$$
The weights $U_i$ are periodic modulo $q$ and all amplitudes are bounded by one. The conclusion is
$$
 \|V_i\|_{U^s([a_i,a_i+m_i))}^{D}
 - \|U_i\|_{U^s(\mathbb Z/q\mathbb Z)}^{D}
   \|F_i\|_{U^s([0,1])}^{D}\longrightarrow 0 .
$$
Measurability and sequential equicontinuity at every interior point suffice for $F_i$. In particular the Lipschitz hypothesis is sufficient. The real moment uses a Lebesgue integral on the base and all steps, with zero extension outside the unit interval. [CubeCoordinates](../AffineElliott/CubeCoordinates.lean) proves that the boundary hyperplanes are null and the normalizing volume is positive.

A short way to avoid partial cells is to integrate over the entire coordinate space. For each residue $r$ and coordinate $x$ sample the integer $q\lfloor mx/q\rfloor+r$. Each residue vector contributes a step function with cells of volume $(q/m)^{s+1}$. [GridCubes](../AffineElliott/GridCubes.lean) sums these integrals exactly to the supported cube sum, with the volume factor. [CubeLimit](../AffineElliott/CubeLimit.lean) applies dominated convergence to the **difference** of the sampled and continuous integrands. The amplitudes themselves need not converge. Averaging the residue factors gives the cyclic Gowers moment and removes any dependence on the starting residue. The constant amplitude gives convergence of the normalizing counts by the same argument.

### Arithmetic profile via a second scale

[ArithmeticCubes](../AffineElliott/ArithmeticCubes.lean) defines the Haar moment by complete finite quotients, with base and steps independent. For a given $z$ take $Q=\lfloor z\rfloor !$, cap the valuations at depth $J$ and average the cube over $\mathbb Z/(MQ^{J+3})$. Both this sequence as $J\to\infty$ and the dyadic Gowers moments of the untruncated arithmetic row as $N\to\infty$ converge to the same value. The proof combines the fixed-period calculation with a uniform mean estimate for truncation.

This gives a way to dispense with a separate argument for conductor growth on profinite cubes. Fix a row and its $z$ first. On an auxiliary scale $N$ set both the multiplicative function and the rough test at each site to its exact finite part $P_j$, with cutoff $N$. Use the same character at height zero. [FlatSites](../AffineElliott/FlatSites.lean) verifies the following properties.

* The new marked row is exactly $P$. The fitted distances are bounded independently of $N$ for each fixed row.
* Once the new split passes $z$, the model kernel is $P_j$. At a lower split $W\le z$ it is exactly the old finite part at $W$.
* The new individual band scalar equals the old one. Above $z$ the new ratio is one.

For a sequence of rows choose $N_i$ after the row, its split and both truncations, so that the finite-quotient limits are sampled with error at most $1/(i+1)$. If the largest conductor tends to infinity, apply the discrete escape result on this scale. For the band estimate apply separated translates on this same scale. [HaarTail](../AffineElliott/HaarTail.lean) proves vanishing in the first case and
$$
 \|P\|_{U^s(\widehat{\mathbb Z})}^D
 -\left|\prod_j a_j\right|^D\|U_0\|_{U^s(\mathbb Z/(M(W!)^{J+3}))}^D \longrightarrow 0
$$
in the second, where $a_j$ denotes the individual band mean and $U_0$ the capped row. The latter holds for arbitrary divergent $W,J$ with every conductor at most $W\le z$. It does not require nonvanishing. This qualitative replacement suffices for the profile limit. The proof does not recover the separate $O_{s,k}(1/W)$ estimate in the manuscript.

### Real maximal decay from fine integer grids

[TameLog](../AffineElliott/TameLog.lean) proves the bounded-frequency factorization on individual blocks. A bound $L$ on the derivative of order $d+1$ on $[a,a+m]$ gives a polynomial of degree at most $d$ whose subtraction leaves Lipschitz constant at most $Lm^d$. Integrate a polynomial for the derivative and choose the integration constant to cancel the residual at $a$, then apply the mean-value estimate. On rescaling the interval the factor $Lm^{d+1}$ is bounded by a fixed multiple of $b_m$. The polynomial disappears on integer cubes and, by arbitrarily fine sampling, on real cubes.

[RealMaximal](../AffineElliott/RealMaximal.lean) gives the high-frequency maximal estimate on the exact intervals $J^*$ by an alternative to the continuous tiling argument. For fixed $X$ and heights, take an auxiliary integer $N$ so large that all finitely many blocks are well approximated by the grid $n/N$. The derivatives of the rescaled phase acquire the exact factors $N^{-j}$. The separated-point interpolation argument uses points $x_i/N$, keeping its constants independent of $N$. This lets us use the discrete paired-box bound on the grid. For every original integer average the resulting nonnegative majorant over the $N$ grid points in its unit cell. Its sum over any block is exactly the grid sum divided by $N$. On the full dyad the final cell can extend past the grid dyad and adds at most one. The finite covering inequality on the original integers now applies unchanged.

In this real estimate the heights can be arbitrary. Choosing $N$ after the data makes $B_*\le XN$ possible in the discrete estimate on the fine grid. The original integer estimate still uses the polynomial height box.

### Assembly of the maximal profile

[GowersProfile](../AffineElliott/GowersProfile.lean) proves the full limit in Theorem 7.2. The theorem **profile_supplied** allows any fixed box exponent. The theorem **profile_limit** uses an optional vector whose absence is certified by the nonexistence of a full vector in the enlarged standard box. The choice can vary at each index. The two reductions to zero are recorded in [CandidateSeparation](../AffineElliott/CandidateSeparation.lean) and [HaarTail](../AffineElliott/HaarTail.lean).

The [shortest exceptional block](../AffineElliott/CriticalBlocks.lean) gives a convenient order of quantifiers. If the sum of the maximal errors exceeds $4\delta X$, choose the least length $m\ge H$ at which some admissible block has error greater than $\delta$. Shorter lengths contribute at most $2\delta X$ to the sum. The frequency $b_m$ must tend to infinity along such counterexamples, by the result for individual blocks at bounded frequency. The high-frequency bound at minimum length $m$ then rules out the remaining mass. This reduction does not need monotonicity of the frequency.

[ProfileTransfer](../AffineElliott/ProfileTransfer.lean) selects the increasing cutoffs only after proving the fixed-period assertion. It uses the bound on the difference of two moments by $2^s$ times the seminorm of the signal difference. All the metric changes are made before taking the local supremum. The additional proof checks both profile statements with the nonvanishing premise discharged.

### Sharpness on every block

[SharpHeights](../AffineElliott/SharpHeights.lean) gets all the moments directly from the coefficient of degree $k-1$ in the Lagrange interpolation formula. This also gives the empty product $c_1=1$ for one form. With a fixed small $\eta>0$ chosen before the distance threshold, the examples in [Sharpness](../AffineElliott/Sharpness.lean) have the following explicit bounds.

* At height scale $X^{k-1}$, the unweighted sum on the closed dyad has modulus at least $X/4$.
* At height scale $X^{k-1}(X/H)^s$, the normalized frequency is exactly $\eta$. On **every** length-$H$ block one can remove a polynomial of degree at most $s-1$ so that all values lie within $1/2$ of a common unit. Thus the twisted sum has modulus at least $H/2$, the Gowers norm is at least $1/6$ and the maximal sum is at least $X/12$. [PureBlocks](../AffineElliott/PureBlocks.lean) includes the endpoints and length one.

[SmallGap](../AffineElliott/SmallGap.lean) treats the case $k=1$, $H\asymp X$ by amplification. For a prescribed gap $\rho>0$, choose an integer $m$ with $m\rho>400$. Taking powers multiplies the squared distance by at most $m^2$, including at nonunits. Separation at the enlarged height now applies. As a result **every** coordinate excludes heights up to half of its absolute height, even for arbitrary characters of modulus at most $X^k$ globally and $X^{k+s}$ locally. The additional build discharges the zero hypothesis in both sharpness statements.

### Polynomial optimization on two grids

[PolynomialTests](../AffineElliott/PolynomialTests.lean) uses integer numerators over a common denominator for the rational polynomials. An optional integer change of origin permits translation between blocks, and zero shift already parametrizes all rational tests. [ZeroGrid](../AffineElliott/ZeroGrid.lean) identifies order-zero cubes with ordinary means. This gives the required Riemann sums with any fixed period, varying bounded weights and equicontinuity in the interior. By sampling the same test on arbitrarily fine grids, [RealTests](../AffineElliott/RealTests.lean) gives the factor 3 in the Gowers bound for the real supremum as well as for the discrete supremum.

[GridMax](../AffineElliott/GridMax.lean) removes the finite nets in the proof of Corollary 7.4. For a given threshold, [weighted Weyl inversion](../AffineElliott/WeylInverse.lean) and [rounding](../AffineElliott/PolynomialSplit.lean) give **one denominator** and a Lipschitz bound for the rescaled error phase. [GridDetection](../AffineElliott/GridDetection.lean) keeps the correlation unchanged, even if the initial point of the block is much larger than the mesh size.

For the lower bound, fix any rational and real tests. Sample their product on a second mesh of length $n$ tending to infinity, keeping the amplitudes fixed. The score tends to the product of their two scores. Above the threshold replace the test on this second mesh by a pair with the uniform denominator and Lipschitz bound. The Riemann errors are then small on **both** meshes of lengths $n$ and $m$, with the original $m$ fixed beyond a common threshold. The new pair defines an admissible test at $m$. Pass to the limit in $n$ and then take the two suprema. This proves the lower bound with the same Weyl estimate as the upper bound and works also in degree zero.

[PolynomialFactor](../AffineElliott/PolynomialFactor.lean) applies the result after removing the low-frequency Taylor polynomial. It also identifies the maximum on a long sample of a fixed periodic weight with the rational supremum.

### The rational supremum on Haar residues

[RationalHaar](../AffineElliott/RationalHaar.lean) defines each rational test integral as a limit on finite quotients and takes the supremum **after** this limit. [RationalSamples](../AffineElliott/RationalSamples.lean) proves uniform convergence in the test. Indeed, for any proposed counterexample sequence of caps and tests, take a second sample long enough for the two fixed-test limits at each index. The discrepancy on that sample is dominated by three times the Gowers norm of the capping error, independent of the denominator. This also identifies the Haar supremum with the limit of maxima over arbitrary real polynomials on long dyadic samples.

[PolynomialProfile](../AffineElliott/PolynomialProfile.lean) now applies the same maximal argument as Theorem 7.2, with scalar exponent one. It includes degree zero, unbounded conductors, supplied candidates and the zero prediction when one site has no candidate. Both statements have been checked with the zero hypothesis discharged.

### Neighbours with arbitrarily slow cutoffs

[WindowCapture](../AffineElliott/WindowCapture.lean) uses an exact change of cutoff. Replace $y$ by $\min(y,Y)$ and use the original marked function as the new cofactor test. The smooth and rough factorizations show that the input has not changed. Theorem 1.1 with exponent $\alpha/2$ now applies on every dyad of left endpoint $\sqrt X\le Y\le X^2$. Raising a lowered cutoff back to $y$ costs at most 8 in squared distance. This gives the prefix estimates used in [StrongMoments](../AffineElliott/StrongMoments.lean).

[NeighborSums](../AffineElliott/NeighborSums.lean) avoids the exceptional random draws in the proof of Corollary 8.5. On a counterexample sequence, a large original sum bounds the norm deficit at the distinguished site. The two unit phases used at a prime above the fixed cap both have the same real inner product with the original value. Thus **every** draw stays within bounded squared distance by [signed_close](../AffineElliott/SignDistance.lean). Choose a large draw and apply distinguished sampling. The only growth required at the other sites is divergence of their cutoffs.

[Neighbors](../AffineElliott/Neighbors.lean) applies this to separated translates, retaining both maximal word tests and all fixed orders of the Gowers norm. The specialization to a fixed strongly nonpretentious function uses the elementary prime budget to raise the cutoff. Both results are checked in the additional build.

### The fixed-prime test in Section 8

* `prime_class_supply` proves unbounded reciprocal mass beyond any fixed cutoff. Mathlib's lower bound concerns the residue-class von Mangoldt series. Multiplication by the distance to the pole permits dominated convergence under the contrary assumption, since \(t\log p\,p^{-t}\le 1\) for \(t>0\). The contribution from higher prime powers has a summable majorant.
* `fixed_prime_criterion` chooses one finite list and one correlation threshold before seeing the data. The only required dilation relations are on coprime arguments for primes on that list. The proof uses the exact prime-divisor variance from the ordinary law and bounds the cost of repeated factors by \(2N\sum p^{-2}\). It is independent of the zero-free half-plane result.

### Two cubes without a prime field

Lemma 8.2 is `katai_cube` in [PrimeCubes](../AffineElliott/PrimeCubes.lean). The input order is $s=d+1$ and the output order is exactly $2(2^s-1)$. Both functions in the conclusion are evaluated at the original integer translations. The offset is computed by exact division since $p\equiv1\bmod a$. Although the norm is on a natural interval, `Katai.covers` quantifies over all integer preimages. In particular the truncation of negative arguments to zero introduces no new support.

The dual function in [DualCube](../AffineElliott/DualCube.lean) uses the normalized cyclic average for the block of length $m$, in the group of order $3m$. The factor at the common starting vertex is supported on the actual preimages in the integers before embedding this smaller block. All other vertices are evaluated in the original cyclic group. Translating the base by $t$ and a single active step by $-pt$ fixes a face from the first cube. Use $-qt$ for the second. [Directional](../AffineElliott/Directional.lean) proves the resulting Cauchy–Schwarz bound over arbitrary finite abelian groups. No inversion of $p$ or $q$ in the group occurs. Thus one may fix the modulus before selecting the prime list, with no use of Bertrand's postulate. The interval $[X/(2(\max A+8)),X/4]$ works simultaneously for the list $A$, taking the maximum of the empty list to be zero. The original, unrounded pair sum also survives restriction to any smaller interval containing the common support.

### Horizontal obstruction for two dilations of one orbit

The algebraic step in the proof of Lemma 8.3 can be made directly on the lower central series. [PairedLayers](../AffineElliott/PairedLayers.lean) takes a rational Lie subalgebra $K$ in the square. In the abelianization take the directions $x$ for which $(q^j x,p^j x)$ belongs to the image of $K$ for some $j>0$. Brackets add the exponents. If the directions span, they generate the last nonzero lower central layer in this form, with no remaining error in the next layer. On a one-dimensional center this gives the entire paired central line in $K$. For the same nonzero vertical mode on both sides the product character is nontrivial on that line since $p^j\ne q^j$. [CommonCenter](../AffineElliott/CommonCenter.lean) obtains the contradiction by choosing an explicit half-turn.

Otherwise the span admits a common nonzero annihilator $\chi$. [PairedForms](../AffineElliott/PairedForms.lean) lifts it separately at each degree to a pair of horizontal forms vanishing jointly on $K$. The lift need not be independent of the degree. The point of [GridInterpolation](../AffineElliott/GridInterpolation.lean) is that the integral adjugate of the Vandermonde matrix isolates precisely the requested coefficient of each projected polynomial. The constant term costs at most one by rounding. [HorizontalGrid](../AffineElliott/HorizontalGrid.lean) and [FiniteEdges](../AffineElliott/FiniteEdges.lean) give one bounded-denominator approximation on the original interval after a finite selection of rational subalgebras. The argument also covers a one-dimensional abelian orbit.

### Fixed geometries through descent

[FixedDescent](../AffineElliott/FixedDescent.lean) chooses the lower dimensional target before taking the limit over the block length. For a horizontal form the resulting geometry depends on the form. In the paired argument the possible forms range over a fixed finite list. In the zero central mode the lower dimensional geometry comes from a fixed central quotient. A surviving nonzero mode retains its scalar action on the entire center.

[DimensionInduction](../AffineElliott/DimensionInduction.lean) uses strong induction on the actual dimension, allowing arbitrary filtration degree at each smaller dimension. A single large block suffices. Only the **uncut** array needs the prime rule in [PrefixTests](../AffineElliott/PrefixTests.lean). Move its interval cutoff to the nilsequence before testing at two primes. The polynomial orbit and observable are unchanged by that restriction. This distinction matters even for a constant array since its restriction to a dyadic interval need not satisfy any dilation identity.

### A finite form of the one-site inverse theorem

Lemma 8.3 is [fh_disk](../AffineElliott/FixedPrimeInverse.lean). Its finite form `FH.finite` allows a wider range of intervals. The left endpoint $l$ can be any positive integer, and $l+m\le C m$ for the length $m$. Given the order, $C$, the positive threshold, a modulus $a>0$ and a lower cutoff $M$, there exists one integer $Q>0$. For $m\ge Q$ it suffices to check the prime rule at $M<p\le Q$ with $p\equiv1\bmod a$. A large norm forces a residue class of modulus at most $Q$ in a subinterval on which the sum has modulus greater than $m/Q$. The proof is by contradiction and gives no numerical evaluation of $Q$.

[EvenIntervals](../AffineElliott/EvenIntervals.lean) embeds the interval into a single marked block. Set the signal to zero at odd indices and insert the original value at twice the input, dividing by the fixed prime mark there. The mark is at least one at each even input and its total mass is at most the block length. The prime rule for odd primes passes to the uncut array with zeros inserted. [EvenOrbits](../AffineElliott/EvenOrbits.lean) changes the orbit variable to $n/2-l$ by a rational polynomial substitution. Its only required evaluations are at even inputs. This also gives exact equality of the unnormalized correlations. The factor from the length ratio is bounded. The argument uses no Dirichlet nonvanishing input.

### Keeping the frequency bound independent of the observation length

For Proposition 8.4 write $V=(\log y)^{1/120}$. The convolution argument of Section 3 can be applied with two different scales. The divisor mass and the frequency range use $y$, while centering still takes place at $X$. In [CofactorDrift](../AffineElliott/CofactorDrift.lean), the common window itself gives $\log(x/d)\le V^{60}+2V^{25}\log y$ at the inner endpoint. In [Center](../AffineElliott/Center.lean) use $\log x\le\exp((\log x)/2)$ for the untruncated power sum. [CutoffRoom](../AffineElliott/CutoffRoom.lean) consequently allows $|t|\le(\log y)^{10}$ with no upper bound on $X/y$.

[SlowAligned](../AffineElliott/SlowAligned.lean) applies this twice. With all primes up to $y$ in the convolution, a large aligned mean forces bounded height by the factor $|1+it|^{-1}$. Splitting the convolution at $\exp((\log y)^{1/3})$ bounds the aligned mean of the centered error instead. The Dirichlet character mask is reinstated by a finite sum over divisors of its level. This permits the proven polylogarithmic-height Halász estimate to serve also for a fixed-height inverse result.

[SlowDetection](../AffineElliott/SlowDetection.lean) composes these estimates. At every fixed positive ratio of endpoints, a nonnegligible character test produces a primitive candidate of bounded level, bounded frequency and bounded squared distance at the full cutoff. Its character induces the conjugate of the test on the test level.

### Bounded twists need only qualitative prime distribution

[CompactSeparation](../AffineElliott/CompactSeparation.lean) gives a way to avoid any quantitative prime number theorem in Proposition 8.4. Compare two bounded-height twists. If their characters do not agree at the product level, choose on each interval $(x,e^d x]$ a reduced residue on which the quotient character, rotated by the power at $x$, has nonpositive real part. Such a residue exists because the sum over the units vanishes. With $d=1/(4K)$ and heights at most $K$, the real part stays at most $1/2$ throughout that interval. [NarrowPrimes](../AffineElliott/NarrowPrimes.lean) uses Mathlib’s fixed-progression prime number theorem to supply a uniform positive fraction of the logarithmic prime sum in the chosen class. Summing over $x=e^{nd}$ now gives a divergent harmonic series.

In [SlowSubtraction](../AffineElliott/SlowSubtraction.lean) a large test against either the original input or the model forces a bounded-height primitive fit by the previous argument. Compare with the specified fit only through the splitting point. The characters must agree. The aligned estimate bounds the difference. The whole argument works in the default library without the extra zero-free hypothesis.

### The two conclusions at an unrestricted site

[SlowSelection](../AffineElliott/SlowSelection.lean) gives a common class-prefix bound in two cases. A missing fit tests the entire signal. A specified fit tests half the error with its original scalar. [OneChoice](../AffineElliott/OneChoice.lean) checks the prime rule on coprime arguments for both cases and transfers the class estimates from phases to arbitrary multiplicative functions. The spliced-input identity controls the approximation of the scalar jointly with the small-prime factor. In the missing case a large class sum itself bounds the prime norm deficit. Each signed realization then inherits the exclusion at a smaller fixed radius. In the specified case the signed distance bound is again deterministic.

[OneResidues](../AffineElliott/OneResidues.lean) and [OneSite](../AffineElliott/OneSite.lean) finish Proposition 8.4. The uniform version `one_site` applies to **every** positive interval of length at least $cX$ ending by $CX$. The statement `single_site` uses the literal window of the paper. For each fixed norm order, threshold and input bound $K$ one may choose an arbitrarily large constant $A$ that works for all $X\ge y\ge A$. It simultaneously bounds the level, the height and the squared distance of the output witness. The error estimate holds for every fit of size at most the original $K$. The theorem has no hypothesis about zeros of $L$-functions.

### Exact intervals and moment recovery in the first application of Kátai

[PairWindow](../AffineElliott/PairWindow.lean) restricts the dual sum to the exact common support of the two dilations. For distinct fixed primes $p,q$, set $Y=2X/(p+q)$. The strict inequalities on the two slopes absorb both fixed offsets for large $X$. The common support is an integer interval in $[Y,2Y]$ and the dual sum forces its length to be at least $\varepsilon X$. [LongBlock](../AffineElliott/LongBlock.lean) applies Theorem 7.2 to this very interval. This saves the perturbation argument for the endpoints of a Gowers cube.

[PairForms](../AffineElliott/PairForms.lean) proves that any collision of the two lists determines the ordered prime pair uniquely for fixed input indices. A finite maximum therefore suffices even when the offsets are treated as reals. [PairMoments](../AffineElliott/PairMoments.lean) tracks the two changes of origin, the bounded errors of alignment and the exact reciprocal gap $1/|p^{-\ell}-q^{-\ell}|$ for each positive degree. The missing frequency cancels the constant moment exactly.

[FastCapture](../AffineElliott/FastCapture.lean) gives the resulting uniform theorem. There is one constant for the cutoff of the first site, the conductor and distance bounds at all remaining sites, and the reconstructed moments. No upper bound on the first cutoff is needed in this direction. [PairAlignment](../AffineElliott/PairAlignment.lean) only uses an absolute height gap of 400. The sharper gap of one in the manuscript is unnecessary for this step.

### The first replacement holds for any selected subfamily

[PartialSwitch](../AffineElliott/PartialSwitch.lean) proves the global Gowers estimate simultaneously for any subset of the sites. Only that subset needs the growth condition and the candidate bounds. The other cutoffs may diverge at unrelated rates. In particular a translated copy of a slow site does not require another inverse theorem. [PartialPhase](../AffineElliott/PartialPhase.lean) keeps each such site unchanged and uses its exact dilation law. [PartialGeneral](../AffineElliott/PartialGeneral.lean) averages the resulting estimates with the same valuation cap at every site.

### The second replacement as a comparison principle

[FreeMultiplier](../AffineElliott/FreeMultiplier.lean) transfers a comparison of two products through an additional bounded multiplier that obeys the fixed-prime rule. Its proof tests only the three differences $FF-GG$, $FG-GG$ and $GF-GG$ on the doubled system, with conjugation on the second copy. [FreeBand](../AffineElliott/FreeBand.lean) applies this to the model. Each fast site can have its own splitting point below $\exp((\log X)^{1/6})$. One freezes the multiplicative function above that point and uses the exact identities for its kernel and its scalar. This comparison alone needs no bound on the distance to the candidate.

### Pullback to a progression using the prime rule

[OneWeighted](../AffineElliott/OneWeighted.lean) derives the periodic case of Proposition 8.4 directly from the finite version of Lemma 8.3. Multiplication by an arbitrary bounded periodic weight preserves the prime rule for primes congruent to one modulo the period. Small sums in residue classes at the product modulus control those of the weighted input.

[StretchCubes](../AffineElliott/StretchCubes.lean) and [StretchAffine](../AffineElliott/StretchAffine.lean) transport the unnormalized cube sum exactly by multiplying all the integer coordinates by the slope. The progression weight is extended by zero off the image. For a prefix of length $t$ in a block of length $m$, the image interval has length $at$. Comparing the two counts gives a uniform bound for the normalized Gowers power, including order one. Short prefixes are handled by their mass. Finally [AbelCubes](../AffineElliott/AbelCubes.lean) performs discrete summation by parts inside the Gowers seminorm. [SlowWave](../AffineElliott/SlowWave.lean) uses this to handle the whole logarithmic phase without discretizing its range. This proof avoids a separate inverse theorem for the pullback.

[FreeNoise](../AffineElliott/FreeNoise.lean) combines both estimates for either form of the single-site test. Each fixed band first gives a periodic approximation at arbitrary accuracy. A diagonal choice of the cutoff then makes the second replacement applicable. No uniform rate in the auxiliary period is assumed.

### Restoration of the first height and the exact splitting points

[RemoveHeight](../AffineElliott/RemoveHeight.lean) divides both the function and its mark by the trial power. The distance identity is exact at every cutoff. A bounded fit of the demodulated function restores a candidate with the trial height plus a bounded correction. [FreeInverse](../AffineElliott/FreeInverse.lean) proves uniform simultaneous recovery by contradiction, including all conductors and normalized moments.

[FreeModel](../AffineElliott/FreeModel.lean) obtains the converse for every supplied system. In the second comparison it uses the smaller exponent $\alpha/2$ on the fast sites, since a fixed dilation may change the endpoint when $\alpha=1$. To recover the prescribed exponent, freeze the first factor at its own model and compare both fast splitting points with exactly the same intermediate product. This proves the stated approximation with no restriction at the endpoint. In both results the nonvanishing premise is vacuous for a single site. The composed checks remove it for every number of sites.

### A common splitting point with exact scalar

[RebaseSite](../AffineElliott/RebaseSite.lean) freezes the multiplicative function at the prescribed splitting point and uses the twist above it. The new rough-part mark is the twist times the original scalar normalized by the actual count $\lfloor X\rfloor$. This keeps it in the disk and restores the original scalar exactly after normalization by $X$. Both the finite arithmetic function and the full model agree exactly at the larger common split. [FreeFormula](../AffineElliott/FreeFormula.lean) applies this to every site, including the cutoff with no rate condition, and proves the formula uniformly over all real subintervals.

### Bounded-step detection at the free cutoff

[FreeProjection](../AffineElliott/FreeProjection.lean) tests the common model against the conjugate of its capped periodic part. If detection fails at every fixed cost then these tests vanish, first for each fixed cap and then for a cap tending to infinity sufficiently slowly. [FreeDetection](../AffineElliott/FreeDetection.lean) uses the resulting bound on the squared mass of the profile to contradict a large Gowers norm. The argument uses the zeroth moment and the higher moments through the same simultaneous fit.

The cutoff threshold can absorb every lower bound on the scale because $X\ge y_0$. In [FreePolynomial](../AffineElliott/FreePolynomial.lean) a fixed cap therefore retains at least half the signal, uniformly over every site, interval and phase. The weighted Weyl bound at its fixed period gives one denominator for all those choices. The one-site argument uses `one_free` and the general case can use the additional verified nonvanishing theorem.

### Keeping the original scale on every projected interval

The classes in Section 9 are sampled on projections of a polytope, which need not lie in the interval used for the original theorem. In particular the scalar in the model still uses $X$. [ScalePrime](../AffineElliott/ScalePrime.lean) makes a prime change of variable. Choose a sufficiently large fixed prime $p$ and write $pn=hm+r$. Replace $f$ by $f'(u)=f(u/p)$ on multiples of $p$, leaving it alone elsewhere. This preserves multiplicativity on coprime arguments. It removes one copy of $p$ even when $p^2$ divides $u$. The squared distance changes by at most one.

Once $p$ lies below each splitting point, the marked function and model at $pL$ agree exactly with the original ones at $L$. The middle factor never sees $p$. [AffinePatch](../AffineElliott/AffinePatch.lean) controls both directions of the binomial change of moments. [PatchInversion](../AffineElliott/PatchInversion.lean) then proves all-order uniformity of the difference on every fixed patch and uniformity of the original class in the absence of bounded fits.

### Short translations instead of Fourier approximation

[LatticeCells](../AffineElliott/LatticeCells.lean) and [LatticeSampling](../AffineElliott/LatticeSampling.lean) handle weights that vary with the scale and track a real profile away from a null set. The residue and continuous parameters are kept separate. The factor $(\lfloor X\rfloor/X)^d$ is included in the value on each tile, so the quadrature is exact before passing to limits.

[LatticeTest](../AffineElliott/LatticeTest.lean) proves that small translations by multiples of the period change these weights by little in normalized mean, uniformly against any disk-valued multiplier. [ShiftAveraging](../AffineElliott/ShiftAveraging.lean) allows the translated weight to be arbitrary on a finite group. The new variable supplies a direction preserving that weight and another preserving the cutoff on the new variable. This costs two applications of Cauchy–Schwarz. The higher auxiliary order is harmless when the univariate estimate is available at all orders.

### A weighted bound on a single affine patch

[LatticeControl](../AffineElliott/LatticeControl.lean) proves a uniform generalized von Neumann estimate for a compact lattice test with moving coefficients. The distinguished factor is read at $(pL(n)-r)/h$ on a patch. Given any additive error, the other term is a fixed constant times the ordinary dyadic norm of order $J+2$, where $J$ counts the other factors. They need only be individually nonparallel to the distinguished direction. They can coincide with each other. The proof chooses a field of size comparable to the scale and checks the support and the step denominators before applying the [short translation argument](../AffineElliott/ShortShifts.lean).

### Exact patch partition and transfer

[PatchCells](../AffineElliott/PatchCells.lean) uses $h=\lfloor 3pn/(4X)\rfloor$ and $r=pn\bmod h$. On a fixed positive range of $n/X$ a large fixed prime $p$ ensures $h\ge 2$, so $m=(pn-r)/h$ belongs to the original closed dyadic interval for $X\ge 4$. This gives finitely many pieces with no discarded grid points, and no transfer of the scale in the scalar. [PatchTest](../AffineElliott/PatchTest.lean) treats the two real faces as null sets and the residue condition by enlarging the period. [QuietLine](../AffineElliott/QuietLine.lean) sums the bounds over the pieces to transfer all-order uniformity to any number of independent coordinates.

### The intrinsic norm in several variables

[ConvexTest](../AffineElliott/ConvexTest.lean) needs only compactness, convexity and nonempty interior. The [cube region](../AffineElliott/CubeDomain.lean) inherits these three properties. Its boundary therefore has Lebesgue measure zero, and its volume is positive. [LatticeNorm](../AffineElliott/LatticeNorm.lean) explicitly identifies the lattice sum with the sum over supported integer cubes and uses exactly the normalization of the one-dimensional theorem. [RegionTriangle](../AffineElliott/RegionTriangle.lean) proves subadditivity on every finite region by embedding all pair sums in a sufficiently large finite group.

[ProductTransfer](../AffineElliott/ProductTransfer.lean) and [ClassSwitch](../AffineElliott/ClassSwitch.lean) transfer cancellation and differences at all orders. Distinct vertices admit separating shifts even for repetitions of the same direction. This gives the same result on compact convex bodies with interior as on polytopes.

### Simultaneous inversion and replacement in every direction

[ParallelClasses](../AffineElliott/ParallelClasses.lean) groups the sites by direction and allows one arbitrary divergent cutoff in each class. The directions need only separate each other by integral shifts and be positive on the body. A common multiple in a direction causes no problem for these statements. [ClassInverse](../AffineElliott/ClassInverse.lean) rules out unbounded fit costs one class at a time. Taking the maximum over the fixed list gives a common constant, and the individual heights have exponent equal to the class size minus one. The replacement theorem takes **any** classwise fit within the bounds. Both statements use the intrinsic lattice norm in [LatticeNorm](../AffineElliott/LatticeNorm.lean).

When each class is a singleton, `singleton_input` supplies the proof in the default library. For general parallel classes the [additional build](weak-unconditional.json) has checked both specializations with the independent proof of nonvanishing.

### Every nonconstant Liouville component cancels

[SignReturn](../AffineElliott/SignReturn.lean) handles a bounded conductor and bounded height uniformly, without a zero-free hypothesis. For a small fixed step $d$, pair primes near $\exp(dn)$ with primes near $\exp(2dn)$, in the residue class 1. At least one of $\cos\theta,\cos(2\theta)$ is at least $-1/2$. Variation across either short logarithmic interval costs at most $1/4$. The lower bound on the harmonic mass in a progression gives a contribution of order $1/n$ on the better interval. Summing the increments of the distances at the two scales gives divergence.

[SignExclusion](../AffineElliott/SignExclusion.lean) first uses the large-height estimate and uniqueness on each fast site. All their signs must be absent and their heights bounded by 400. The zeroth moment then bounds the height on the free site. The two-scale argument excludes the one remaining sign. When the class has size one the first step is empty.

[ClassObservation](../AffineElliott/ClassObservation.lean) sums the parity expansion. The constant parity gives exactly the means in the paper, via the trivial character and height zero. The normalized error is allowed to have a fixed bound on a patch, so finite sums of errors pose no normalization issue. [MultiObservation](../AffineElliott/MultiObservation.lean) proves the resulting assertion in every positive order under the original free cutoff restriction in each class.

### Comparing two lattice scales

[RealCap](../AffineElliott/RealCap.lean) removes the discrete sampling restriction. The arithmetic row at a common split $z$ admits fixed-period approximants with errors small in every Gowers order as the cap grows slowly. It suffices that the conductors are bounded and $z$ lies below the admissible split. No fit in the pretentious metric is required for this step. [PeriodicPatch](../AffineElliott/PeriodicPatch.lean) builds the same approximants at two different real scales. Flattening the sites before the prime change of variable keeps all the original character factors.

For a period $q$ on the patch index, [PatchResidue](../AffineElliott/PatchResidue.lean) recovers the index modulo $q$ from the original residue modulo $hq$. An approximation of fixed depth therefore belongs to the lattice test, with a larger fixed modulus. [ComparePatch](../AffineElliott/ComparePatch.lean) chooses a single slowly increasing depth so that the fixed-depth comparison still holds while both Gowers errors tend to zero. [CompareProduct](../AffineElliott/CompareProduct.lean) adds the independent directions one by one and works even when some initial factors are left unchanged. In particular it avoids assuming a uniform convergence rate for test functions of increasing period.

### A joint Haar limit without a directionwise factorization

[JointResidue](../AffineElliott/JointResidue.lean) uses one common residue vector. In particular all class evaluations see the *same* random input. It defines the integral by a limit of complete averages with increasingly many valuation digits. [PatchLoss](../AffineElliott/PatchLoss.lean) controls the error by counting arguments of each affine form on the image of the patch. This applies to the exact arithmetic data at any fixed common split containing the conductors.

[HaarSampling](../AffineElliott/HaarSampling.lean) proves convergence of the defining averages. For each fixed depth one first samples a compact body with positive projections. The patch loss tends to zero along every sequence of increasing depths and scales. The constant real weight isolates the residue average because the body has positive volume. A second application with an arbitrary bounded phase continuous on the body identifies the limit with the corresponding weighted sample.

[JointFormula](../AffineElliott/JointFormula.lean) allows the sites, conductors within a fixed bound, common split, periodic weight and real test to vary. For each row choose a second scale large enough to realize its own Haar average, then compare with the original scale. This avoids any assertion of uniformity in the modulus of the complete quotient.

### The full mean in several variables

[DirectionalPhase](../AffineElliott/DirectionalPhase.lean) bounds the variation of the phase on each projection. If the scaled projection stays above $c$, use the original moment bounds at scale $cX/2$, increasing their constant by at most $\max(1,2/c)^k$ for a class of size $k$. The first derivative bound now applies on the whole positive ray starting there. This argument also works for nearby points outside the body.

[ClassFactors](../AffineElliott/ClassFactors.lean) reads the amplitude at its original scale on every site. It uses [RebaseSite](../AffineElliott/RebaseSite.lean) to express each exact arithmetic factor at a common split, without changing its values. [JointModel](../AffineElliott/JointModel.lean) recombines the class phases as the exponential of their sum. Finally [MultiFormula](../AffineElliott/MultiFormula.lean) sums over the actual lattice points, with normalization $X^{-d}$, and passes from the original row to the model by patch uniformity. The arithmetic and phase computations are independent of the nonvanishing input. It enters only in the replacement for classes of size at least two.

### Detection on a box

[ResidueBox](../AffineElliott/ResidueBox.lean) proves the equality between the intersection in the theorem and a sum along a grid of translates of the zero extension. In fact the box can be chosen to be an axis-parallel cube centered at an integer point, with that same point specifying the residue class.

[BoxCancellation](../AffineElliott/BoxCancellation.lean) translates the base of a supported cube in every coordinate by short multiples of the test period. The other cube coordinates stay fixed. If all grid sums are small then every such weighted lattice mean is small. [BaseWeight](../AffineElliott/BaseWeight.lean) keeps the original periodic weight at the initial vertex, including its zeros.

[MixedVertices](../AffineElliott/MixedVertices.lean) replaces the other vertices while leaving the initial one intact. Their arithmetic factors can be inserted successively by the [patch comparison](../AffineElliott/SilentAverage.lean). The remaining real phases are admissible lattice tests. Thus [BoxUniformity](../AffineElliott/BoxUniformity.lean) forces every cube moment to tend to zero if box detection fails. [BoxDetection](../AffineElliott/BoxDetection.lean) combines the contradiction with the simultaneous character and height bounds.

### Local uniformity of the complex array

[NilSources](../AffineElliott/NilSources.lean) extends the descent to every finite collection of frozen observables satisfying the native complexity bounds. The orbit still varies. At a prescribed accuracy, finitely many observables on finitely many geometries approximate every test, uniformly in the integer argument. Conjugating the test before approximation gives the orientation in the printed sum.

[NilMaximum](../AffineElliott/NilMaximum.lean) bounds the actual supremum over polynomial nilsequences and subintervals, allowing both choices to vary separately for each start. [NilInverse](../AffineElliott/NilInverse.lean) translates and conjugates a witness from the inverse theorem and obtains an averaged estimate for the integer cube seminorm. [LocalArray](../AffineElliott/LocalArray.lean) combines the two conclusions. The base $Y$ may vary between two fixed positive multiples of $X$. This includes the requested $Y=bX$ by `Comparable.scale`.

The proof uses the [alternative terminal estimate](../AffineElliott/MellinTransfer.lean). The stronger quantitative Lemma 10.2 is proved [separately](#real-band-starts-and-lengths).

### The complex limit law after Proposition 2.1

The proof order matters. [OneArray](../AffineElliott/OneArray.lean) obtains Proposition 2.1 from real projections with slowly varying phases and [Sampling](../AffineElliott/Sampling.lean) proves Proposition 2.2 independently. Neither result uses the complex law in §11. We can therefore apply both propositions to that law. This gives a stronger conclusion for the arrays under consideration. Each conditional mean given the base and **every** other letter vanishes.

* [RationalSampling](../AffineElliott/RationalSampling.lean) rewrites the translate $n+a/b$ as the affine form $bn+a$ with a unit scalar depending only on the denominator and the row. The distinguished rational shift must occur only once. All remaining shifts may repeat, including with both orientations. [LogSampling](../AffineElliott/LogSampling.lean) transfers the estimate to the original weights $1/n$ on arbitrary compact time intervals by summation by parts.
* [ArrayLaw](../AffineElliott/ArrayLaw.lean) specifies the cylinder formulation of the limit on a finite slice $(l,r]$. It asks for convergence of the actual weighted samples on each initial time segment with every finite conjunction of residue tests and each monomial in the letters and their conjugates. These are tests of the paper's vague limit since the two time boundaries have measure zero. No independence or vanishing moment is assumed. As in the statements of the lemmas we work with a given subsequential law.
* [LawFields](../AffineElliott/LawFields.lean) identifies the least sigma algebra making the time, all residues and any specified set of letters measurable. [Threshold](../AffineElliott/Threshold.lean) uses polynomial approximations to continuous ramps and dominated convergence, allowing atoms in the distributions of the real and imaginary parts. [ExteriorTests](../AffineElliott/ExteriorTests.lean) extends the identities to the generated sigma algebra.
* [ConditionalProducts](../AffineElliott/ConditionalProducts.lean) proves conditional cancellation even with repeated other letters. [ExteriorMeans](../AffineElliott/ExteriorMeans.lean) proves Lemma 11.1 with the simultaneous zero version on every finite time slice. The base contains time, so the same version works on a countable cover of the time axis. The conclusion concerns first powers at the distinguished site. It does not assert independence of the complex coordinates.
* [Recovery](../AffineElliott/Recovery.lean) proves Lemma 11.2 for every positive integer scale. Use the zero observation on the full target space. Every sliding word is zero, the dictionary has cardinality one and the recovery error vanishes exactly for any version of the conditional mean. This argument is specific to the analytic assumptions of Proposition 2.1. The divisor-exchange argument of the paper has broader structural uses.

### The weighted local estimate from conditional centering

[ExponentialScore](../AffineElliott/ExponentialScore.lean) proves an estimate for any fixed disk word. Write $u_v$ for the nonnegative weights measurable from the base, and $a_v$ for the real part of the product of the letter at $v$ with the word at $v$. For every real $t$,
$$
\exp\left(t\sum_v u_v a_v-\tfrac12t^2\sum_v u_v^2\right)
\le \prod_v (1+a_v\tanh(tu_v)).
$$
The product on the right integrates to the mass of the slice. Remove its factors one at a time by conditioning on the base and the other letters. This argument needs neither a pointwise cutoff on the weights nor conditional independence.

[ScoreMajorant](../AffineElliott/ScoreMajorant.lean) averages the products over a finite dictionary. [LawNet](../AffineElliott/LawNet.lean) covers all the native tests including an arbitrary constant phase, so the bound on real parts controls the modulus. [WeightedPeak](../AffineElliott/WeightedPeak.lean) proves continuity of the supremum as a function of the finite input and hence measurability.

At fixed mesh $\delta>0$, the logarithm of the dictionary size is at most $C_\delta\log P$ eventually. [PeakEstimate](../AffineElliott/PeakEstimate.lean) takes $t=P^{-1/2}$ to obtain the upper bound
$$
(3 C_\delta+29)\frac{\log P}{\sqrt P}+3\delta .
$$
First send $P$ to infinity and then $\delta$ to zero. [SliceDensity](../AffineElliott/SliceDensity.lean) proves directly from the sample limits that the projected measure of each residue modulo $M$ is at most $3/M$ if the ratio of the time endpoints is at most $5/2$. [PrimeWeights](../AffineElliott/PrimeWeights.lean) uses the exact prime marks and the complete-period second moment to bound the integral of $\sum_v u_v^2$ by $3P(1+16\log P)$. [MarkedLaw](../AffineElliott/MarkedLaw.lean) proves Lemma 11.3 uniformly for all sufficiently large integer scales.

**Verification correction.** The first commit of Recovery used an unqualified `primes` that resolved to the prefix of primes in the outer namespace. Both occurrences now read `Chowla.Law.primes`. The equality `recovery_band` separately checks the formula with the interval $[P,2P)$ written out. The one-word proof works for any finite prime set and was unchanged.

## A uniform subpower version of Lemma 10.2

[TerminalDyad](../AffineElliott/TerminalDyad.lean) proves a replacement for the terminal estimate. For any fixed positive integer $k$, put $R_Z=\log\log Z$ and
$T_k=\exp((\log R_Z)^k)$. With integer band starts $P,Q$ and block length $h$, the bound for the average of the suprema is $1/T_k$ at complexity $T_k$. This holds eventually for every array satisfying the two estimates in Proposition 2.1. The extra build discharges the nonvanishing hypothesis in this assertion too.

* [TerminalScale](../AffineElliott/TerminalScale.lean) transports the same row when $|\log Z-\log X|\le E(\log\log X)^2$. The exponent in the twists is unchanged. The prime range still admits half the original exponent.
* [TerminalRanges](../AffineElliott/TerminalRanges.lean) retains the different logarithms in the two band ranges, the lower bound on the first reciprocal mass, $h\ge Q^{20}$ and $\log h\le C(\log\log Z)^2$. It suffices to take the lower exponent for $Q$ at least $10^6$. The mass of the complete second band follows from a prime count. The transferred estimates now allow $\log P\le 2R_Z$ and the quadratic bound on $\log h$ throughout.
* [TerminalMass](../AffineElliott/TerminalMass.lean) controls the absolute error in the marked mass at the loss required to retain separated blocks. The argument includes the empty tuple. [CommonTerminal](../AffineElliott/CommonTerminal.lean) permits varying geometry and dimension up to the fixed bound. It uses OpenAI's common variable-dimension model before applying descent.
* [TerminalMaximum](../AffineElliott/TerminalMaximum.lean) takes the supremum independently at each start. Its finite-sum argument needs no attaining maximizer. The theorem `one_test` gives the actual interval sum including the periodic multiplier, the ordered marks with repetitions and the native polynomial orbit. Passing from integral to real $Z$ costs at most a factor of two, absorbed by proving the stronger $T_k^{-2}$ bound first.

For every fixed $\eta>0$, $T_k=o(P^\eta)$ in these ranges. Thus this proves an alternative sufficient for the application to local uniformity. The [power bound](#a-power-saving-for-all-filtered-tests) requires a different dimension descent. The existing descent spends a polynomial in the logarithm of the complexity. At $T=P^\eta$, that polynomial can exceed $\log(h/Q)$ for every choice of $\eta$ when $h=Q^{20}$. Merely decreasing $\eta$ in that descent would leave a gap.

## The power estimate for a common twist

The Archimedean step of Lemma 10.2, pp. 40–42, can be proved with the power in the paper. This is an independent strengthening of the subpower proof. It applies for every fixed $j$, including zero, and for all the indicated terminal bases and band exponents above.

Choose $\alpha=\min(1,c/8)$, $U=(\log Z)^\alpha$, and $K=P^{\alpha/8}$. The implied constant in the twist hypothesis is absorbed because $4\alpha<c$. After extracting the common divisor of a residue and the full ordered prime tuple, [PowerBudget](../AffineElliott/PowerBudget.lean) bounds the cofactor sum by $8Y/U^4$ on its enlarged range of size $Y$. The finite Mellin and character estimates in [PowerMellin](../AffineElliott/PowerMellin.lean) give $10^{20}ZK^2/U$ on disjoint subintervals. The grid does not require differentiating the signal or the prime phases.

Since $P\le(\log Z)^2$, $10^{20}K^3\le U$ eventually. Thus [PowerRanges](../AffineElliott/PowerRanges.lean) bounds the sum of absolute values by $Z/K$ on disjoint subintervals in $[Z,3Z]$ whenever the number of intervals times $h$ is at most $3Z$. Every multiplier may have a different period up to $K$. Only the twist frequency is common. For any prescribed exponent $F>0$ one can write $K=(P^\eta)^F$ with $\eta=\alpha/(8F)$.

[PowerWindows](../AffineElliott/PowerWindows.lean) partitions **all** starts according to their residues modulo $h$. Within each class the blocks are disjoint. [ZeroStep](../AffineElliott/ZeroStep.lean) gives the sliding bound $Zh/K$ for any common frequency up to $X^G$ with $G$ fixed and nonnegative. At zero frequency this proves the power bound for the full supremum in Lemma 10.2 whenever the dimension or degree bound is zero. A constant nilsequence can be absorbed in the periodic multiplier. This last assertion allows $\eta=\min(1,c/8)/8$.

## The power estimate for real polynomial phases

[PowerPeak](../AffineElliott/PowerPeak.lean) proves the power bound of Lemma 10.2 for the supremum over all phases $e(F(n))$ with $\deg F\le s$, $F$ real, and all subintervals and periodic factors of period at most $P^\eta$. The polynomial, including all of its coefficients, can depend on the start. No restriction on denominators is imposed. In the proof one can replace $s$ by $s+1$ to include $s=0$ in the same argument.

The following refinements recover fixed powers in the analytic and scalar parts of the proof.

1. [PhaseCut](../AffineElliott/PhaseCut.lean) pads an interval of length $M$ to a group of order $2M$. The polynomial is evaluated only on the occupied half of that group. Polynomial invariance of the Gowers norm there and the cyclic interval transfer give a detector with cost **linear** in the log sensitivity $p$. In degree $s+1$, one can use $4(2^{s+2}+1)p$ for $p\ge8$. The additional log cost for the periodic multiplier is at most the logarithm of its $\ell^1$ norm on a period.
2. [PhasePair](../AffineElliott/PhasePair.lean) forms a product on each overlap. [PowerSlide](../AffineElliott/PowerSlide.lean) keeps the log sensitivity and log detector cost independent. This permits a fixed high moment in [PowerCosts](../AffineElliott/PowerCosts.lean). The result controls the mass error for the ordered joint mark and the fluctuations of the inner mark in a pair of dilated tests.
3. Write $T=\exp(\theta\log\log Z)$ for a sufficiently small fixed $\theta>0$. Set $p=512\log T$. At the level of separated blocks, [PowerGraph](../AffineElliott/PowerGraph.lean) takes density and individual correlation thresholds $T^{-3}$ to graph density and overlap thresholds $T^{-16}$. The periodic factors on both sides can have period up to $T^{16}$. The two labels need only act by unit phases, since the cofactor estimate uses absolute values before passing to the graph.
4. [PowerFit](../AffineElliott/PowerFit.lean) and [PowerExclude](../AffineElliott/PowerExclude.lean) apply scalar synchronization. The losses are fixed powers of $T$. A common frequency on the retained vertices contradicts [PowerBlocks](../AffineElliott/PowerBlocks.lean) once $\theta$ has been chosen in terms of those powers, the twist saving and the lower band exponent. The inequality $P\le(\log Z)^2$ gives the final exponent $\eta=\theta/2$.

## The power estimate on commutative geometries

[PowerTorus](../AffineElliott/PowerTorus.lean) extends the power bound to arbitrary **commutative** filtered geometries of fixed bounded dimension and degree. Dimension and geometry can vary inside the supremum. Consequently the power bound holds on the entire native test class if the filtration has step at most one or if the dimension bound is at most two. [SmallGeometry](../AffineElliott/SmallGeometry.lean) checks the dimension argument. A nonzero bracket gives two independent vectors, and a nonzero central vector gives a third independent direction.

The size estimate behind the proof is also useful in the noncommutative case. Let $p$ denote a log complexity bound, $T=e^p\ge4$, and $m$ a fixed dimension bound. For at most $m$ central directions of rational log height at most $p$, [CircleCost](../AffineElliott/CircleCost.lean) bounds the displacement constant by $T^{m+3}$. Applying the explicit Fejér truncation of the torus action with error $1/(4T^3)$ gives frequency bound $T^{3m+31}$ and at most $T^{2m(3m+31)}$ terms. [PowerModes](../AffineElliott/PowerModes.lean) implements this with the same frequencies for all observables on a given geometry. Each component has log complexity at most $p+1$.

For the commutative application use all basis directions. [StrongMode](../AffineElliott/StrongMode.lean) selects a component separately on each retained block, using the bound on its marked mass. The observable then gives a scalar polynomial phase times a constant of modulus at most one. The constant is absorbed in the periodic weight. Choosing the original exponent smaller by the fixed factor $4+2m(3m+31)$ suffices for this reduction.

## Stretched exponential saving for the full terminal class

[Stretched](../AffineElliott/Stretched.lean) proves the following intermediate estimate, including noncommutative geometries. Under the hypotheses and integer conventions above, for some fixed $0<\delta\le 1/2$ take
$$
T=\exp((\log P)^\delta).
$$
The normalized mean of the suprema at complexity and period at most $T$ is eventually at most $1/T$. The exponent is independent of the block, the geometry, the two prime bands, their admissible subset and the block length on the specified sequence of terminal bases. The additional build proves `terminal_stretched_unconditional`. The [later proof](#real-band-starts-and-lengths) gives $P^\eta$ for arbitrary noncommutative geometries in the stated coordinate convention.

**Why the scale can be improved.** Put $R_Z=\log\log Z$. Let $u(Z)$ be any function at least $\log R_Z$ with $u(Z)^k<R_Z$ eventually for every fixed natural $k$. [The growth interface](../Chowla/Terminal/Limits.lean) replaces the original scales at every stage of the induction by $\exp(u(Z)^k)$. Its default recovers the previous descent. The polynomial losses in log complexity are absorbed by increasing $k$. The arithmetic parameter in the detector still uses $\log R_Z$, and [the check of the two budgets](../Chowla/MarkedGraph/Scene.lean) keeps this parameter separate from $u(Z)$.

[ArrayRows](../AffineElliott/ArrayRows.lean) fixes the array and admits every allowed choice at each row. [FlexibleDescent](../AffineElliott/FlexibleDescent.lean) uses the power version of the scalar estimate to stop the induction at any fixed degree. The dimensions, the resulting degrees and the indices of the scales have finite bounds at every step. The common-model step and [FlexibleMaximum](../AffineElliott/FlexibleMaximum.lean) then prove the required bound with $T=\exp(u(Z))$. The threshold can depend on the entire function $u$.

**Extracting an exponent.** Suppose every choice $u(Z)=R_Z^{1/(n+1)}$ fails arbitrarily far out, starting at $n=0$. Choose a failing row $i_n\ge n$ for each $n$. On the selected bases set $u$ equal to the maximum of $\log R_Z$ and $R_Z^{1/(n+1)}$, using the *first* occurrence of a repeated base. Elsewhere take $u=\log R_Z$. For each $k$, the bases coming from $n<k$ form a finite set. Outside it, the required $k$th power bound holds eventually. But increasing $u$ enlarges the test class and decreases the target upper bound. The failures persist on the chosen rows, a contradiction. [PaceDiagonal](../AffineElliott/PaceDiagonal.lean) proves this monotonicity argument for general decreasing predicates. Finally $\log P\le 2R_Z\le R_Z^2$ eventually, so halving the exponent yields the stated estimate.

For each fixed $k$ this improves the earlier bound with $T_k$. Indeed $\log P\ge (a/2)R_Z$ eventually, and $(\log R_Z)^k=o(R_Z^\delta)$. The argument supplies no effective lower bound on $\delta$.

## Asymptotic Elliott with two cutoffs

Klurman, Mangerel and Teräväinen state [Conjecture 2.12](https://arxiv.org/pdf/2304.05344v2)
with the distance at $X$, height $A X^{k-1}$, and lower bound $A$ on
the distance. This differs from the condition in Corollary 1.2, where
the sum over primes goes up to the height and the lower bound is on
the squared distance. There is also a uniformity issue. A threshold
for $X$ depending on $A$ does not directly give a bound along all
sequences $X \ge A \to \infty$.

[AsymptoticElliott](../AffineElliott/AsymptoticElliott.lean) returns to the
inverse estimate. For a fixed error tolerance, apply `prefix_capture`
with exponent two at $N=\lfloor X\rfloor$. Once $X\ge 2$,
$X\le N^2$. The character has modulus at most $K$, the frequency
has size at most $K N^{k-1}$ and the squared distance at $X$ is at most
$K$, where $K\ge 1$ is independent of $A$. Taking $A\ge K+1$
therefore gives a contradiction. The lower bound on $X$ is independent
of $A$, and can be absorbed into the lower bound on $A$ when $X\ge A$.

The statement `asymptotic_elliott` also allows a bounded periodic weight,
positive integer slopes and any distinguished site. To recover Conjecture
2.12 take unit slopes, distinct positive shifts and the constant weight
one of period one. The result includes $k=1$.

For the square-distance hypothesis in [Tao's Conjecture 1](https://terrytao.wordpress.com/2015/10/30/a-small-remark-on-the-elliott-conjecture/),
`varying_primitive` only tests primitive characters of conductor at most
$A$. This suffices because the witness supplied by the inverse argument
is primitive. The functions are one-bounded and the shifts distinct,
as specified in the paragraph after Corollary 1.2. The threshold on $X$
is again independent of $A$. For the exact unweighted KMT assertion
`kmt_elliott` writes the infimum explicitly and evaluates each factor at
$n+h_i$. The shifts may include zero.

## Both parts of the corrected Elliott conjecture

[CorrectedElliott](../AffineElliott/CorrectedElliott.lean) states
[Conjecture 1.3 of Tao and Teräväinen](https://arxiv.org/pdf/1809.02518v2#page=2)
with the infimum of the distance over $|t|\le X$, for every fixed
character. To deduce the pointwise condition `Strong`, first take the
infimum above the square root of the desired bound. The lower bound
zero for the set of distances permits comparison with each of its elements.
No minimizer or continuity assertion is needed.

In `corrected_elliott`, one limit is the average over exactly
$\lfloor X\rfloor$ terms, the other the harmonic average over the same
range. The first follows by applying the ordinary form of Corollary 1.3
at the integer part of $X$. For the second, `prefix_mass_tendsto` uses
$H_N\ge\log(N+1)$ to verify the divergence condition of the window
form. Negative shifts use the zero extension on nonpositive arguments.
Changing that convention on finitely many terms does not affect either
limit.

## An inverse-square lower bound with independent cutoffs

For every fixed $A>0$ and $\varepsilon>0$, all sufficiently large integers $N$
admit a pair of tests on the rough parts of $n,n+1$ with both marginal
means of modulus at most $\varepsilon$ and discrepancy of modulus at least
$1/\max(1,A)^2-\varepsilon$. The same tests work for **all pairs**
$1\le y_1,y_2\le(\log N)^A$. This strengthens the obstruction in §6 of
the first edition. We do not claim an optimal constant for $A>1$.

**Relation to the author's other work.** The same constant already
occurs in [A product criterion for ordinary correlations of multiplicative
functions](https://doi.org/10.5281/zenodo.25212956), Theorem 7.1 and
§§7.1–7.3, pp. 23–26. That theorem allows general affine forms, individual
thresholds and completely multiplicative phases with pointwise product
one at the primes. For $y_j\ge2$ and
$\log(\max_j y_j)=o(\log X/\log\log X)$ its lower bound for the
modulus of the weighted correlation is the product of the individual factors
$\min(1,\log\log X/\log y_j)$ up to a relative error tending to zero.
Here the proof for two consecutive integers uses an elementary
positive quadratic form to choose a bounded multiple of a single
frequency. It also checks the marginal means and the order of the
quantifiers for the full rectangle of thresholds. The product-criterion
paper is a comparison, with no input from it required by the Lean proof.

Write $L=\log N$ and suppose $A\ge1$. The cost from the primes
$P=\{p:L<p\le L^A\}$ has two distinct components. First, the Mertens
estimate in [ReciprocalBand](../AffineElliott/ReciprocalBand.lean)
gives $W=\sum_{p\in P}1/p=\log A+o(1)$. Second, take
$T(t)=\sum_{p\in P}\cos(t\log p)/p$. For any initial frequency $t_0$,

$$
\sum_{0\le i,j\le M}T((i-j)t_0)
 =\sum_{p\in P}\frac1p\left|\sum_{j=0}^M p^{ijt_0}\right|^2\ge0.
$$

The diagonal contributes $(M+1)W$. Thus some $1\le m\le M$ satisfies
$T(mt_0)\ge-W/M$. Choose $M$ large in terms of $A$ and the allowed error
before taking $N$ large. [WaveEnergy](../AffineElliott/WaveEnergy.lean)
and [PairChoice](../AffineElliott/PairChoice.lean) prove that we can
retain the alignment through $L$ while choosing
$N^{1/4}\le t=mt_0\le N^{1/2}$ with $W-T(t)\le\log A+2\delta$ for any
fixed $\delta>0$.

Since $p$ cannot divide both $n$ and $n+1$, the two first-order losses
are disjoint. [NeighborCost](../AffineElliott/NeighborCost.lean) and
[NeighborPrime](../AffineElliott/NeighborPrime.lean) bound the loss of
the real part of the local average by
$x_p=2(1-\cos(t\log p))/p+4/p^2$. For $p>L\ge16$,
$x_p\le8/p\le1/2$. Using $1-x\ge\exp(-x-2x^2)$ on this range,
[PairSurvival](../AffineElliott/PairSurvival.lean) bounds the modulus
of the product over $P$ from below by

$$
\exp\left(-2(W-T(t))-\frac{132}{\lfloor L\rfloor}\right).
$$

The main integral for the joint average is $N+o(N)$, and both
individual means are $o(1)$ in this frequency range.
[PairLimit](../AffineElliott/PairLimit.lean) combines all errors.
The tests $d^{it}$ and $d^{-it}$ already work simultaneously at every
**common** cutoff up to $L^A$. This uses the fact that each omitted
factor has modulus at most one.

For independent cutoffs, [IndependentCuts](../AffineElliott/IndependentCuts.lean)
uses the identity $R_Y(R_y(n))=R_Y(n)$ for $1\le y\le Y=L^A$.
Apply $R_Y$ to the observed input of each test first. This preserves
both the endpoint joint average and the two endpoint marginal means
exactly. For $0<A<1$ restrict the range obtained with $A=1$.
The tests ignore both signs throughout. The argument uses no
nonvanishing conjecture.

## A fixed twist and the cost of exceptional primes

[UniformConductor](../AffineElliott/UniformConductor.lean) strengthens the finite mean conclusion of [the conductor argument](#a-second-scale-for-the-conductor-bound). The order of proof is essential. Lemma 5.1 already has a proof from weak inversion. The following improvement uses Theorem 1.1 **after** that proof. As in the inverse theorem, the Lean statements take the Dirichlet nonvanishing input.

**No upper bound on the support modulus.** In `uniform_conductor` let $M$, the forms and $\delta>0$ be fixed. For each $Q\ge1$ consider completely multiplicative phases $F_j$ agreeing on primes outside $Q$ with characters at levels dividing $Q$. At the primes of $Q$ the unit phases are arbitrary and may be chosen separately. Suppose the modulus of the profinite mean with an arbitrary disk-valued weight of period $M$ is at least $\delta$. If $F_j$ agrees away from $Q$ with a primitive $\chi\bmod q$, then
$$
q\le K,\qquad \sup_Y\mathcal D(F_j,\chi;Y)^2\le K
$$
with the same $K$ for all $Q$, all the phases, the weight and the site. The second bound includes the sum of the costs of all the exceptional primes. The preliminary proof by weak inversion only controlled $q$ for $q\le Q\le q^d$ at fixed $d$. The new proof does not impose that comparison. The more general `uniform_block_rigidity` only assumes the cap approximation for the functions and the following density condition at the indicated site.

**Rigidity for a fixed twist.** Let $f$ be one-bounded and multiplicative. Suppose that for a fixed primitive character $\chi$ and a real $s$,
$$
\mathcal D(f,\chi n^{is};X)^2=o(\log\log X).
$$
For each fixed polynomial height bound $X^D$, if $f$ admits primitive fits with conductor and squared distance at most $K$ for arbitrarily large $X$, then
$$
\operatorname{cond}(\chi)\le K,\qquad
\mathcal D(f,\chi n^{is};Y)^2\le K\quad\text{for every }Y.
$$
In particular, under the displayed density condition, strong nonpretentiousness is equivalent to unbounded distance from this one fixed twist. Without that condition the equivalence is not asserted.

[Divergence](../AffineElliott/Divergence.lean) gives the proof. The separation estimate identifies the primitive characters. For each fixed $\rho>0$ a frequency gap at least $\rho$ costs at least $c(\rho)\log\log X$. Raise the quotient of the twists to a fixed power $m>400/\rho$ and use the large-gap estimate. The power multiplies the cost by at most $m^2$, including on nonunits. The original cost between the two fits is $o(\log\log X)$ by the triangle bound with a disk-valued center. Thus the heights in the bounded fits approach $s$. At any fixed prime cutoff $Y$ use monotonicity and continuity in the height. Passage to primitive characters for a fixed imprimitive test has bounded cost.

**Application.** Choose a truncation depth so that the two errors, between the limiting mean and the truncated mean and between the truncated mean and a dyadic sample, cost at most $\delta/4$ each. The same depth works on arbitrarily large integer multiples of $M Q^{J+3}$. Apply Theorem 1.1 to those samples with $y_j=X$. The resulting $K$ depends only on the fixed data, and the height is eventually at most $X^k$. For each fixed $Q$ the initial upper bound $2\sum_{p\mid Q}1/p$ is finite, so the density condition holds with $s=0$. The rigidity argument removes that dependence on $Q$.

## A single test from a persistent prime bias

The [criterion](../AffineElliott/PersistentBias.lean) in the preceding section can use substantially less information. This extension was obtained during formalization. No priority or optimality claim is intended.

Write $R_X=\log\log X$. Fix a primitive character $\chi$, a real $s$, and $h(n)=\chi(n)n^{is}$. For a one-bounded multiplicative function $f$ put
$$
B_f(Y)=\sum_{p\le Y} f(p)\overline{h(p)}/p.
$$
Assume that for some $\eta>0$ and **every sufficiently large** $Y$,
$$
|B_f(Y)|\ge\eta\sqrt{R_Y}.
$$
The argument of the complex sum can vary with $Y$. Then the strong nonpretentiousness condition of Corollary 1.3 is equivalent to $\mathcal D(f,h;X)\to\infty$. In particular, in this class it suffices to check divergence at the one prescribed twist to obtain ordinary and logarithmic cancellation. The density condition above implies this assumption since $\Re B_f(Y)=\sum_{p\le Y}1/p-\mathcal D(f,h;Y)^2$.

**Why several scales matter.** Suppose at arbitrarily large $X$ there is a primitive fit $g(n)=\psi(n)n^{it}$ with $\mathcal D(f,g;X)^2\le K$, conductor at most $K$ and height at most $X^D$. Fix $\rho>0$. Consider the case $\psi\ne\chi$ or $|t-s|\ge\rho$. Then
$$
\sup_{0\le Y\le X}|B_g(Y)|=o(\sqrt{R_X}).
$$
[PrimeWave](../AffineElliott/PrimeWave.lean) bounds the reciprocal-weighted integral for a principal character at nonzero frequency. On each unit cell replacing $1/v$ by the reciprocal of the upper endpoint costs at most the drop of $1/v$. Those errors telescope. The integral of $v^{it-1}$ on $[a,b]$ has modulus at most $2/|t|$ for $a>0$, and summation by parts removes the remaining logarithm.

[PrimeWaveError](../AffineElliott/PrimeWaveError.lean) subtracts the integral before summing the errors of the prime estimate. For fixed exponent $A$ covering the product modulus and the height difference, the contribution from $a<p\le b\le X$ has error at most
$$
4(4+144000((2A+7)\log X)^3)/\sqrt a,\quad a\ge2.
$$
Here $a,b$ are integer endpoints and the main term is the sum of the weighted unit cells. [PrimeWaveBound](../AffineElliott/PrimeWaveBound.lean) splits at $\lfloor(\log X)^{10}\rfloor$. The lower primes cost only $\log R_X+O(1)$ and the upper primes cost $O_\rho(1)$.

[PrimeBias](../AffineElliott/PrimeBias.lean) takes $E(Y)=B_f(Y)-B_g(Y)$. For large $Y$ and $0\le Z\le Y$, Cauchy–Schwarz gives
$$
|E(Y)-E(Z)|^2\le 4R_Y\big(\mathcal D(f,g;Y)^2-\mathcal D(f,g;Z)^2\big).
$$
Choose $0<c<1$ with $4Kc\le(\eta/4)^2$. At any fixed finite number of consecutive scales $R_Y=R_X,cR_X,c^2R_X,\ldots$, the bound on $B_g$ gives $|E(Y)|\ge(\eta/2)\sqrt{R_Y}$. At the next scale $R_Z=cR_Y$, the energy inequality starting at zero gives $|E(Z)|\le(\eta/4)\sqrt{R_Y}$. Each interval therefore consumes at least $\eta^2/64$ of squared distance. [BiasScales](../AffineElliott/BiasScales.lean) iterates the argument for a number of intervals chosen **before** $X$ tends to infinity. Taking more than $64K/\eta^2$ contradicts the bounded fit. Thus its character must be $\chi$ and its height must approach $s$. Restriction to fixed prime prefixes gives the claim.

**Example.** The [explicit unimodular function](../AffineElliott/BiasExample.lean) has $h=1$. At prime $p$ let $T$ and $T'$ be the sums of $1/\ell$ for primes below $p$ and up to $p$, respectively. Give $f(p)$ real part $1/(\sqrt{1+T}+\sqrt{1+T'})$ and choose the sign of its imaginary part to bring the running imaginary sum towards zero. Extend completely multiplicatively. Then $\Re B_f(X)=\sqrt{1+\sum_{p\le X}1/p}-1$ exactly and $|\Im B_f(X)|\le1/2$. The proof checks $\sqrt{R_X}/4\le |B_f(X)|\le2\sqrt{R_X}$ and $\mathcal D(f,1;X)^2\ge R_X/4$ eventually. This shows the difference between the two hypotheses, without asserting a sharp transition.

**Literature check.** [Frantzikinakis, Definition 3 and Proposition 6.1](https://arxiv.org/abs/1606.08420v2) give the definition of strong aperiodicity and a sufficient criterion when almost all prime values are roots of unity of bounded order. The displayed example has infinitely many real parts at the primes. [Klurman, Mangerel and Teräväinen, Lemma 6.1](https://arxiv.org/abs/2304.05344v2) start with small distances on sets of scales of positive lower logarithmic density. Here the lower bound for the prime correlation is imposed at all large cutoffs and even sparse bounded fits are controlled. [Renard, Theorem 1.2](https://arxiv.org/abs/2609.37332v1) treats the case of a nonpretentious function equal to one away from a set of primes of relative density zero.

## Loss at the last step of Section 10

**Source.** Lemma 10.2 and its application in the last comparison of the iteration, pp. 40–43. The question about the exponent in the lemma is distinct from the smallness of the term actually used. The latter can be settled explicitly.

Put $R=\log\log X$, $0<\delta\le1$ and $Z_*=\delta^{-100}$. Suppose $Z_*\le\log R$ and $\log P\ge aR$ with $a>0$. For each fixed integer $d\ge0$ and $J\le(\log R)^d$ the extra factor has logarithm bounded above by

$$
 \sqrt{Z_*}+2J\log(1/\delta)
 \le (2J+1)\log R \le 3(\log R)^{d+1}.
$$

This is eventually at most $(\log P)^\eta/2$ for each $\eta>0$. Thus after multiplication by $\exp(\sqrt{Z_*})$ and division by $\delta^{2J}$, the stretched exponential bound still gives $\exp(-(\log P)^\eta/2)$. The dependence on $J$ here is only in the numerical loss. The number of arithmetic marks in the terminal estimate and the bounds on degree and dimension stay fixed.

[TerminalMargin](../AffineElliott/TerminalMargin.lean) proves the estimate for the actual maximal averages and deduces the uniform little-o statement for $\delta=(\log\log\log H)^{-c/100}$, $0\le c\le1$, $H\le\lceil R^{12}\rceil$ with $\log\log\log H\ge1$. The proof uses the same threshold as the [length iteration](../Chowla/Ladder/Spacing.lean). See also [the unconditional version](../ElliottExtensions.lean). This verifies the loss comparison. It does not improve the exponent in the noncommutative case of Lemma 10.2.

## Compiling the nonvanishing argument in the same project

The [module port](../AffineGRH) places the entire dependency closure of the upstream theorem in Lake. To reproduce the port compare [the first manifest](../scripts/grh/grh.json) and [the additional edits](../scripts/grh/modules.json) with the pinned source. All 802 modules were reconstructed from that source. Beyond the common changes to imports, whitespace and headers, 41 files needed additional edits for visibility or elaboration. The theorem used here is [New.grh](../AffineGRH/New/Reduction/OneSidedBound.lean#L244). The [specializations](../ElliottUnconditional.lean) share their statements with the earlier separate build.

[The ten comparison targets](../ElliottSolution.lean) import the proofs directly. The [challenge](../ElliottChallenge.lean) only imports Mathlib and gives the definitions needed to read the targets. [The registration audit](registration-axioms.json) checks the ten targets, the nonvanishing theorem, the 79 declarations from the earlier composition and the further specializations in [ElliottExtensions](../ElliottExtensions.lean), including the uniform conductor bound and the prime bias criterion. All use only the standard permitted axioms. Sources, compiler and dependency pins are given in the repository. This is a local audit.

## A conductor bound with no bound on the modulus

**Source.** Corollaries 1.2 and 1.3, pp. 2–3, and the reductions to primitive characters. This elementary identity records exactly the loss at the primes removed by inducing to a new level.

For a primitive character $\chi$ of conductor $q$, write $\chi_b$ for its lift to a positive multiple $b$ of $q$. Set $u_p=\Re(f(p)\overline{\chi(p)}p^{-it})$. Then

$$
\min_{q\mid b} \mathcal D(f,\chi_b n^{it};X)^2
=\sum_{p\le X}\frac{1-\max(0,u_p)}p
\ \ge\ \tfrac12\mathcal D(f,\chi n^{it};X)^2.
$$

Every prime with $u_p<0$ can be included in the modulus. At a prime already dividing $q$ the two choices coincide. The inequality follows term by term from $-1\le u_p\le1$. The [minimum](../AffineElliott/InducedDistance.lean) is proved for any starting character. The factor two is attained at every $X\ge2$ by Liouville, the primitive principal character and height zero.

[StrongConductor](../AffineElliott/StrongConductor.lean) consequently allows the level to depend on $X$ without any size restriction. Strong nonpretentiousness is equivalent to uniform divergence at cutoff $X$, over all characters of conductor at most $A$ and all $|t|\le X^d$, for every fixed $A$ and every positive integer $d$. For primitive characters, apply the original condition at $X^d$ and use the bound for changing the cutoff. The passage to all levels then uses the inequality just proved. No assumption on Dirichlet zeros enters these equivalences.

**Why the shifts must be distinct.** In [Conjecture 1 in Tao's 2015 note](https://terrytao.wordpress.com/2015/10/30/a-small-remark-on-the-elliott-conjecture/) the displayed formulation says “integers” while the preceding discussion specifies distinct integers. We use the latter condition and one-bounded functions. [RepeatedShift](../AffineElliott/RepeatedShift.lean) checks the boundary. For every fixed $A$ and all sufficiently large $N$, the Liouville function has squared distance greater than $A$ at cutoff $N$ from every twist of conductor at most $A$ and height at most $AN$. Yet duplicating the shift gives an ordinary mean exactly equal to one. The [proof](../ElliottExtensions.lean) supplies the nonvanishing input in the distance estimate. This example also distinguishes the repeated case from the distinct shifts in the Tao–Teräväinen formulation.

## Matching the two Lean environments

The first comparison of the exported candidate (revision `9e7fc9f51e39`) failed at the type of `corrected`. The mathematical statements in the sources agreed. Comparing the elaborated expressions of all ten statements and their shared definitions showed two sources of dependence on the surrounding module.

* The solution imported the complex commutative C*-algebra instance through its dependencies. The smaller Mathlib specification inferred a different path to the topology used in the three limit statements. The specification now imports `Mathlib.Analysis.CStarAlgebra.Classes` explicitly.
* In `Observation.mean`, the complex numeral two generated different names for an auxiliary proof in the two modules. Both definitions now cast the natural number two. [The dependent calculation](../AffineElliott/WaveMarginal.lean) explicitly simplifies that cast.

The corrected files yield the same expressions for the ten types and for the types and bodies of the 37 shared definitions after erasing binder names. This check diagnoses differences between modules. It is separate from checking the exported proofs with an independent kernel.

## Uniformity over the arrays in the stretched estimate

**Source.** Lemma 10.2, p. 40. Fix the exponents $\gamma,c>0$ in Proposition 2.1, the constants for the scale ranges, the number of marks, the degree and the dimension. For the integer parameters and filtered tests of [the stretched estimate](#stretched-exponential-saving-for-the-full-terminal-class), [FiniteTerminal](../AffineElliott/FiniteTerminal.lean) gives one $A\ge2$ with the following property. At every sufficiently large $X$, take any single row satisfying the prime identities of Proposition 2.1 and the bound
$$
\left|\sum_{n\le y}r(n)\chi(n)n^{it}\right| \le y(\log X)^{-c}
$$
for $q\le(\log X)^A$, $|t|\le X^A$ and $|\log(y/X)|\le A(\log\log X)^2$, with every character modulo $q$. The terminal bound holds with $T=\exp((\log P)^{1/A})$ throughout the allowed range, including all eligible $Z$. Thus a single range of twists suffices and the exponent is independent of the row.

**Proof.** If this fails for each $A=n+2$, choose a violating row at $X_n\ge n+2$ and a violating base $Z_n$. Every fixed twist range is eventually covered, with constant one. Apply the sequential stretched estimate. Its positive exponent is eventually greater than $1/(n+2)$. The suprema can only decrease, and the required bound can only increase, when the exponent decreases. This contradicts the selected failures. For the original sequence hypothesis with arbitrary implied constants, first choose $A$ for the exponent $c/2$. The factor $(\log X)^{c/2}$ eventually absorbs the single constant at that $A$. Only the threshold for $X$ may then depend on the sequence. The argument does not compute $A$ or give the power of $P$ from the first edition.

## A finite inverse criterion for a single array

**Source.** Propositions 2.1 and 2.2, p. 5. The analytic estimate and the sampling step give a finite consequence for which the sizes of the prime ranges at the sites are quite different.

Fix the forms $a_jn+b_j$, with positive slopes, and distinguish site zero. Assume $a_0b_j\ne a_jb_0$ for each $j>0$. Fix $M\ge1$ and $\delta>0$. [FiniteArrayInverse](../AffineElliott/FiniteArrayInverse.lean) gives an integer $A\ge1$ such that at every sufficiently large $X$ the following holds. Write $L=\log X$, $R=\log L$. Use arbitrary disk-valued functions $r_j$ with exact prime dilations by unit phases at
$$
p\le L^A \quad(j=0),\qquad p\le A \quad(j>0).
$$
If the absolute weighted correlation sum on any interval in $[X,2X]$ is at least $\delta X$ for any one-bounded $M$-periodic weight, there is a character $\chi$ modulo $q\le L^A$, a real $|t|\le X^A$ and $X/L^A\le y\le XL^A$ such that
$$
\frac{1}{y}\left|\sum_{n\le y}r_0(n)\chi(n)n^{it}\right| >
\exp(-(\log R)^A).
$$
The other forms may coincide with each other. The row need not be multiplicative away from the specified small primes. This is a detection statement. Its lower bound tends to zero and its cutoff is ineffective. The pretentious-distance conclusion of Theorem 1.1 uses additional arguments.

**Why a single range suffices.** Otherwise choose a failing example with $A=i+1$ and $X_i\ge i+1$. The [short-window estimates](../AffineElliott/ShortWindows.lean) for the distinguished row give convergence in the filter of arrays used in the proof of Proposition 2.1. Indeed, for a fixed test of order $a$, changes of base cost at most $3aR$ in logarithmic distance. The saving on the chosen sequence absorbs the required factors since $(\log R_x)^k\le(\log R)^{2k}$ when $|\log(x/X)|\le aR$ and $X$ is sufficiently large. Apply the prefix moment theorem to this row. Each other site eventually has the requisite phases for every fixed dilation, by prime factorization. The distinguished sampling theorem makes the normalized sum tend to zero, contradicting $\delta>0$.

## Allowing errors in the prime identities

**Source.** The exact identities in Proposition 2.1, p. 5, and the proof of the finite criterion above. [RobustArray](../AffineElliott/RobustArray.lean) proves the same conclusion with an error tolerance. Only dilations ending below $Y=X(\log X)^A$ must be checked. The order of choice is forms, period, lower bound $\delta$, then $A$ and $\varepsilon>0$, then $X$, rows, weight and interval.

At each site $j$, let $e_j(m)$ be any nonnegative upper bound for
$$
|r_j(m)-\omega_j(p)r_j(m/p)|\qquad (p\mid m,\ p\le D_j)
$$
over the prime divisors in the given range, where $D_0=L^A$ and $D_j=A$ for $j>0$. The phases have modulus one. It suffices that
$$
\sum_{m\le Y}\frac{e_0(m)}m\le \exp(-(\log R)^A),\qquad
\sum_{m\le Y}\frac{e_j(m)}m\le\varepsilon\quad (j>0).
$$
An integer with several bad prime divisors may be charged only for the largest error. Identities holding exactly up to $Y$ give zero cost, by `DilationBudget.of_exact`.

[PrimeRepair](../AffineElliott/PrimeRepair.lean) replaces $r_j(n)$ by $\omega_j(u)r_j(v)$, where $u$ is the $D_j$-smooth part of $n$, $v=n/u$, and $\omega_j$ is extended completely multiplicatively. Stripping one prime at a time visits distinct divisors of $n$. The total error up to $z\le Y$ is consequently bounded by
$$
\sum_{n\le z}\sum_{d\mid n}e_j(d)\le z\sum_{d\le Y}e_j(d)/d.
$$
[RepairCorrelation](../AffineElliott/RepairCorrelation.lean) uses injectivity at each site to control the change in the affine sum. Take $\varepsilon=\delta/(2(s+1)C)$ where $s$ counts the other sites and all forms are at most $CX$ on the interval. For large $X$ this retains at least $\delta X/2$. Apply the finite criterion at this level with exponent $B$ and take $A=B+1$. [RepairDetection](../AffineElliott/RepairDetection.lean) transfers the detected twist back to the original row, using $\exp((\log R)^A)\ge2\exp((\log R)^B)$ eventually. This yields precisely the stated threshold at exponent $A$.

## Common geometry with polynomial losses

**Source.** Lemma 10.2, cofactor comparison on pp. 42–43. [PolynomialSelection](../AffineElliott/PolynomialSelection.lean) covers varying noncommutative geometries. At fixed degree and dimension bounds $s,m$, one can move a positive fraction of the selected blocks to a single rational model at polynomial cost in the initial complexity $T=e^p$, $p\ge1$. The tests retain their exact values at every argument.

Here is an explicit exponent. Write $K_s$ for the universal BCH denominator bound in the imported library. Put
$$
c_{s,d}=K_s+2d^3+1+9(d^3+(s+1)d^2),\qquad M_{s,m}=7c_{s,m}+2 .
$$
The final complexity is at most $T^{M_{s,m}}$ and the retained fraction is at least $T^{-M_{s,m}}$.

* [Integral cover](../AffineElliott/FixedCover.lean). For a model with lattice grid parameter $\ell\le e^p$, the construction gives an integral sublattice with grid at most $K_s\lceil e^p\rceil^{d^3}\ell$. Its logarithm is at most $(K_s+2d^3+1)p$.
* [Counting](../AffineElliott/FixedPigeonhole.lean). There are $d^3+(s+1)d^2$ rational entries in the structure constants and layer bases. Keep a common coordinate list, then one common integral grid.
* [Transport](../AffineElliott/FixedModel.lean). The Lipschitz multiplier of the equivalence of models is $2(2d+1)\le e^{6p}$. The norm bound and values are preserved. [BoundedModel](../AffineElliott/BoundedModel.lean) allows the original dimension to vary up to $m$.

[OneGeometry](../AffineElliott/OneGeometry.lean) uses this estimate to reduce the desired power bound to exclusion of a family of large correlations on a single geometry. More precisely, it suffices to exclude `CommonPeak` at logarithmic cost $\beta R_Z$ for some $\beta>0$, uniformly over all admissible common models. The initial selection of separated blocks costs $3p$ in addition to the model cost $M_{s,m}p$. This proves the required dependence on complexity at the model-selection step. The subsequent comparison and dimension descent have to preserve a power as well.

## A direct unweighted graph in Section 10

**Location.** Lemma 10.2, the cofactor comparison after the Archimedean estimate, in particular the replacement of $\nu$ by 1 after the displayed square.

**Simplification.** The selected tests need no discrepancy bound in this argument. Put $M=\lceil3X/Q\rceil$ for the integer dyadic base $X$, let $U$ be the outer band of primes, and write $A$ for the aligned test. With $B(m)=\sum_{q\in U}\omega(q)A(qm)$, apply Cauchy–Schwarz directly to the exact identity
$$
 V_U\sum_{1\le n<3X} f(n)A(n)=\sum_{1\le m<M}r(m)\nu(m)B(m).
$$
Since $|r|\le 1$, the squared modulus is bounded by
$$
 \left(\sum_{1\le m<M}\nu(m)^2\right)
 \left(\sum_{1\le m<M}|B(m)|^2\right).
$$
[GlobalMarkMoment](../AffineElliott/GlobalMarkMoment.lean) bounds the first sum by $M K^2$ with $K=((\log\log Z)^5(2+2j))^j$ for fixed $j$. The estimate counts repeated primes as well. It is global and $K$ is smaller than every fixed positive power of $P$ eventually. A lower bound $\eta K X$ on the absolute correlation therefore gives
$$
 \eta^2 X |U|^2 \le 16 Q \sum_{1\le m<M}|B(m)|^2 .
$$
[PlainEnergy](../AffineElliott/PlainEnergy.lean) proves this normalization. On expansion the factors $\omega(q)\overline{\omega(p)}$ disappear when taking absolute values. [PlainGraph](../AffineElliott/PlainGraph.lean) gives the symmetric graph with parameters $\eta^2/4$ if $4\le \eta^2 |U|$. The proof reuses the zero-mark expansion with identically zero fluctuation.

**Quantitative check.** For $T=\exp(\alpha\log\log Z)$ with $0<16\alpha\le1$, $K\le T$, $T\ge200$ and $T^{16}\le |U|$ eventually. For blocks of density $T^{-3}$ with correlation at least $hT^{-3}$ each, take $\eta=2/T^8$. The lower bound above follows from $\eta K\le 1/(100T^6)$. The retained density and overlap threshold are exactly $T^{-16}$. [UniversalGraph](../AffineElliott/UniversalGraph.lean) proves this simultaneously for all families of supported unit tests. This removes the need for V, (A.73) in the cofactor comparison and any bound for a nilsequence detector at this step. The argument does not remove the later geometric comparison of the retained edges. It leaves the previous formal proof of the inverse theorem unchanged.

**Independent check by dilation.** [UnmarkedWindows](../AffineElliott/UnmarkedWindows.lean) proves a second finite comparison. If $(2P)^j\le\min(Z,h)$, one may remove all small marks with cost $6^j$ at the same nilsequence budget on dyads $Z/d$ and lengths $H$ with $1\le d\le(2P)^j$ and $h\le Hd\le3^jh$. [DividedOrbits](../AffineElliott/DividedOrbits.lean) preserves the geometry on restriction to multiples. Dividing the length by the full tuple need not leave enough room at the last level of the iteration in §10. The unweighted graph proof avoids that restriction.

## Power losses in the reduction to a central character

**Location.** The last paragraph of the proof of Lemma 10.2 invokes the nonabelian argument of V, pp. 95–97. The following part of that argument is now checked for the filtered tests, including an explicit dependence on the input height.

**What had to change.** A bound $\exp((p+C)^C)$ in terms of the logarithmic complexity $p=\log T$ is too costly if $T=P^\eta$. At fixed dimension and step one can keep $\exp(Cp)$ throughout the following operations.

1. [AdaptedFamily](../AffineElliott/AdaptedFamily.lean) uses a single central basis ordered by filtration weight, without changing the test values. The matrix and a rational section transport the two lattice inclusions. The metric comparison uses the forward entries of the change of basis.
2. [FixedCenter](../AffineElliott/FixedCenter.lean) applies rational elimination to the adjoint matrix, with at most $d^2$ rows, to give a basis of the center. [CommonMode](../AffineElliott/CommonMode.lean) then selects a common frequency across many of the original blocks. A block-dependent frequency alone would be insufficient to select a common quotient line.
3. For a center of rank at least two, two integer coefficients annihilate the selected frequency. The linear combination uses the periods of the central directions, including their denominators. At rank one the zero frequency also gives an invariant line. [PowerCenter](../AffineElliott/PowerCenter.lean) treats both cases.
4. [PolynomialQuotient](../AffineElliott/PolynomialQuotient.lean) transports a bounded generating family of an ideal to a quotient model, with bounds for its bracket, lattice, filtration and projection. [PowerDrop](../AffineElliott/PowerDrop.lean) uses the line from step 3. The resulting niltest has exactly the original values. Its Lipschitz loss includes a [reconstruction estimate](../AffineElliott/FixedReconstruction.lean) with the dimension and the step held fixed.
5. [CentralPeak](../AffineElliott/CentralPeak.lean) multiplies the corresponding costs over the dimensions, a finite list independent of $T$. Each invariant line strictly lowers the dimension.

**Precise remaining input.** [GraphCriterion](../AffineElliott/GraphCriterion.lean) proves a sufficient condition for the power estimate in the array and terminal ranges. It suffices to exclude, eventually for some $0<\alpha\le 1/16$, the configurations in [CentralGraph](../AffineElliott/CentralGraph.lean). Here $T=\exp(\alpha\log\log Z)$, the model is common and adapted, the Lie algebra is noncommutative with a one-dimensional center, and each test carries a nonzero central character. The density and per-block correlation parameters are $T^{-3}$, the symmetric graph parameters $T^{-16}$. The Archimedean input and the abelian case are supplied by the previous power estimates. What remains is to rule out these configurations, including the comparison of polynomial orbits and its consequences. The criterion by itself does not give the general power saving.

## Two sufficient estimates for the power bound in Lemma 10.2

**Question.** Can the central graph be excluded by the same induction as in V with the power $T=P^\eta$ of the paper? In the Lean model the induction now works provided two local bounds hold. The [precise implication](../AffineElliott/PowerCriterion.lean) has these hypotheses as ordinary arguments. The proof never imports an axiom asserting either bound.

**First estimate.** [PairRate](../AffineElliott/PruneScale.lean) compares two different blocks with different prime labels. It applies to a common adapted, noncommutative geometry with rank-one center and nonzero central characters. At inverse overlap $\exp(16p)$, a comparison at logarithmic cost $cp$ is needed for $c$ depending on the step and the dimension. This includes a decomposition of the joint orbit and exclusion of each of the two independent central actions from its rational subgroup.

**Second estimate.** [ProjectionRate](../AffineElliott/GraphDescent.lean) concerns the graph whose edges identify the two projections by rational Lie algebra automorphisms. For each $\tau>0$ a sufficiently small positive input exponent $\kappa$ must yield a common horizontal obstruction at cost $\tau\log\log Z$. This obstruction uses one rational linear form, while the approximating polynomials of degree at most $2s$ may vary by vertex.

**Steps verified between and after these estimates.**

* [FixedAlternatives](../AffineElliott/FixedAlternatives.lean) separates deficient projections from identifications, controlling both the forward map and its inverse. [PowerAligned](../AffineElliott/PowerAligned.lean) bounds the horizontal approximation from a deficient projection. [PowerPrune](../AffineElliott/PowerPrune.lean) either finds a common obstruction or retains a graph with linear identifications. At logarithmic budget $q$ for alignment, the graph density after pruning is at least $\exp(-(3d+4)q)$.
* [HorizontalStep](../AffineElliott/HorizontalStep.lean) works on the kernel of the rational form. [FixedSubalgebra](../AffineElliott/FixedSubalgebra.lean) controls the induced lattice. [KernelObservable](../AffineElliott/KernelObservable.lean) controls the change of observable, including the translations which can vary with the block. The new dimension is strictly smaller.
* [GraphDescent](../AffineElliott/GraphDescent.lean) extends the degree-$s$ obstruction by zero coefficients to match the other branch. [GraphInduction](../AffineElliott/GraphInduction.lean) chooses the exponents uniformly over a finite set of dimensions. The step can increase after passing to the kernel. The filter in [PowerCriterion](../AffineElliott/PowerCriterion.lean) allows a separate eventual threshold for each fixed step.

**Scope.** The result concerns the filtered rational BCH tests in this repository. The [coordinate comparison](#from-malcev-coordinates-to-the-filtered-bound) below handles the broader test description in the paper.

## The projection estimate in Lemma 10.2

**Status change.** [PowerProjection](../AffineElliott/PowerProjection.lean) proves the second estimate above, for every step $s\ge 2$ and dimension $d$. It uses the same Dirichlet nonvanishing input as the arithmetic part of the paper. The theorem `terminal_power_of_pairs` leaves only the first estimate among the two local hypotheses.

**Why the power survives.** The prime graph theorem in [FrequentStatement](../Chowla/PrimeTwist/FrequentStatement.lean) already accepts any parameter $2\le T\le |\mathcal P|^c$ and returns a cost $T^C$. The constants depend on the dimension and polynomial degree. It suffices to apply that result with a small positive exponent, while keeping the cost of preparing and reading the graph polynomial.

1. [TwoStepFrame](../AffineElliott/TwoStepFrame.lean) uses a rational two-step projection of the noncommutative Lie algebra. [FrameProbes](../AffineElliott/FrameProbes.lean) clears both projected coordinate systems with a single denominator for each edge.
2. [LinearWindow](../AffineElliott/LinearWindow.lean) estimates the projected slow terms on the full interval around the original block. [LinearProjected](../AffineElliott/LinearProjected.lean) uses the exact two-step product law, including the bracket terms, to cancel the middle orbit.
3. [PaletteCost](../AffineElliott/PaletteCost.lean) pays for the choice of automorphism and denominator and the change of orientation. [LinearCut](../AffineElliott/LinearCut.lean) gives a symmetric graph with these two choices fixed.
4. [PowerGeometry](../AffineElliott/PowerGeometry.lean) verifies the hypotheses of the graph theorem at the prime scale. [PullSymmetry](../AffineElliott/PullSymmetry.lean) chooses one side with at least half the selected vertices, then pulls the common form back by the same automorphism on every selected vertex. [ProjectedObstruction](../AffineElliott/ProjectedObstruction.lean) assembles the estimates before taking the limit in the scale parameters.

The dependence on dimension is essential to this proof. The constants are allowed to grow as the dimension varies. The eventual bound is uniform over all models within the fixed dimension limit.

## A quantitative horizontal character in the noncommutative case

**Location.** Section 10, Lemma 10.2, passage from pair correlation to factorization in a rational subgroup.

**Checked reduction.** [PairCriterion](../AffineElliott/PairCriterion.lean) reduces the pair estimate to a criterion for one product orbit. The logarithm of the allowable complexity has to grow at most linearly with the input parameter $p$. A larger polynomial in $p$ can consume the power saving in the statement. All constants here can depend on the fixed step and dimension.

**First obstruction.** [FrameDichotomy](../AffineElliott/FrameDichotomy.lean) applies to an adapted rational model of step $s\ge 2$ and positive dimension. If its observable has a nontrivial central eigenvalue and the progression average has modulus at least $\exp(-p)$, there is a nonzero integral horizontal form of size at most $\exp(Cp)$. Its phase has smoothness norm at most $\exp(Cp)$. The constant is independent of the choice of rational lattice, the progression length and the coefficients of the orbit subject to the stated hypotheses.

* [CoordinateBCH](../AffineElliott/CoordinateBCH.lean) identifies the two group laws. The proof uses a Lie algebra over the dual numbers, a first derivative at zero and a finite expansion for the logarithmic velocity. Uniqueness follows by multiplying a solution by the inverse one-parameter group and proving each coordinate is constant.
* [FrameHeight](../AffineElliott/FrameHeight.lean) sorts the given weights and dilates every basis vector by the same positive integer. The first-kind integral grid is closed under BCH and maps into the original lattice. [IntegerLattice](../AffineElliott/IntegerLattice.lean) checks integrality through both triangular changes of variables. The resulting quotient map can have finite fibers. Injectivity is unnecessary.
* [FrameMetric](../AffineElliott/FrameMetric.lean) bounds left translations one coordinate at a time. [FrameMean](../AffineElliott/FrameMean.lean) uses invariance of integration over the cube and the eigenvalue to prove the mean is zero. [FrameBias](../AffineElliott/FrameBias.lean) shifts the index by one to match the equidistribution theorem exactly.
* [FramePhase](../AffineElliott/FramePhase.lean) returns to the original horizontal form. [PowerBackSubstitution](../AffineElliott/PowerBackSubstitution.lean) converts finite differences of the shifted phase into coefficient estimates. Its triangular matrix is integral, with diagonal $j!$.

**Source and reproducibility.** The coordinate dichotomy is `QuotientGroup.coord_malcev_dichotomy_uniform` from [formal-papers](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Dynamics/NilfactorGowers). The [verification script](../scripts/check_malcev.py) checks the 20 original Git blobs, replays the recorded line edits and compares the resulting files byte for byte. Run `python3 scripts/check_malcev.py --source /path/to/formal-papers` with a local checkout of that revision, or omit the argument to fetch the pinned files. The public code uses the Apache 2.0 license.

## A power saving for all filtered tests

**Result.** [TerminalPower](../AffineElliott/TerminalPower.lean) proves `LastBlock.terminal_power`. For fixed degree and dimension there is $\eta>0$ with the bound $P^{-\eta}$ at logarithmic complexity $\log(P^\eta)$. The proof covers noncommutative geometries that vary from one starting point to the next. The preceding entries record the order in which the individual cases and reductions were obtained. This result settles the last pair comparison left in the entry on [projection](#the-projection-estimate-in-lemma-102).

**Factorization.** In the notation of the previous entry, let $\chi$ be the horizontal character and let $w_i$ denote the weights of the adapted basis. Choose a nonzero coordinate of $\chi$ with **largest** weight and rescale that basis vector to $U$ with $\chi(U)=1$. Then $x\mapsto x-\chi(x)U$ preserves every layer. In layers of higher weight the character vanishes. In lower layers the vector being subtracted belongs to the layer. This choice is what permits an induction with the same filtration degree.

1. [SelectAxis](../AffineElliott/SelectAxis.lean) and [AxisSplit](../AffineElliott/AxisSplit.lean) decompose the scalar phase into a slow polynomial $a$ and a rational one $z/m$ with integral numerator polynomial. For every integer $c$ one has an exact identity of polynomial orbits $g=E_c b_c R_c$, where $E_c$ is the line in direction $U$ with parameter $a+c/m$, and $R_c$ the same line with parameter $(z-c)/m$. The middle factor takes values in the kernel. [AxisModel](../AffineElliott/AxisModel.lean) puts it on a smaller rational model, with the restricted filtration, and proves that its inclusion recovers the middle orbit coefficient by coefficient.
2. [AxisPeriod](../AffineElliott/AxisPeriod.lean) chooses $c$ from one residue class modulo $m$ times the grid of the lattice. On the chosen progression the right factor belongs to the lattice. [FreezeAxis](../AffineElliott/FreezeAxis.lean) freezes the left factor at the first term. If the original bias is at least $e^{-p}$, one progression retains bias at least $e^{-2p}$ and has length at least $H e^{-C_s p}$, with $H$ the reference scale. [KernelSampling](../AffineElliott/KernelSampling.lean) constructs the translated observable and checks the transfer of the central eigenvalue condition.
3. The induction hypothesis controls the orbit on the smaller model. [PushHeight](../AffineElliott/PushHeight.lean) bounds the cost of the inclusion. [PushSplit](../AffineElliott/PushSplit.lean) combines the slow and rational terms in the prescribed order. [KernelReturn](../AffineElliott/KernelReturn.lean) recovers the factorization in the original space. All three costs on the logarithmic scale are linear in $p$ for fixed dimension and step. Their constants may increase at each dimension.
4. [SubgroupCriterion](../AffineElliott/SubgroupCriterion.lean) takes the maximum over the lower dimensions, proves the progression criterion and supplies `LastBlock.fixed_pairs`. The [pair argument](../AffineElliott/PairCriterion.lean) applies this to a single trajectory in the product dimension. [PowerProjection](../AffineElliott/PowerProjection.lean) then gives the stated saving.

**Uniformity.** The row version [UniformPower](../AffineElliott/UniformPower.lean) puts the exponent before the choice of array. For fixed prime and twist exponents, the same finite test as for the stretched estimate works with a power. The constant $A\ge 2$ controls all three twist ranges and the saving exponent is $1/A$. A diagonal argument supplies $A$ without a numerical value. This is a separate proof from the stretched estimate used in Theorem 10.1.

**Conventions.** This statement uses [integer band starts and lengths](../AffineElliott/TerminalRanges.lean), real $X,Z$, the sum over $Z\le u<2Z$ divided by $Zh$, and [filtered rational BCH tests](../Chowla/Terminal/Native.lean). The integer parameters refer to bands and block length only. The interval endpoints, periodic weight, group, observable and orbit can vary with $u$. Interpreting an arbitrary polynomial in logarithmic coordinates with the metric and rationality of V, Theorem A.16, is justified next for the coordinate formulation. The arithmetic input is stated explicitly in the main library. [ElliottExtensions](../ElliottExtensions.lean) applies the proof of nonvanishing to each of the three power statements.

## From Malcev coordinates to the filtered bound

**Source.** The test class in Lemma 10.2 of the first edition, p. 40, refers to V, Theorem A.16. In particular, the polynomial degree bound applies to the coordinates of $\log g$ individually. Requiring the coefficient of degree $i$ to belong to the $i$-th layer of one preassigned filtration would be an extra condition.

**Coordinate statement.** [MalcevPower](../AffineElliott/MalcevPower.lean) proves the estimate for [Malcev.Test](../AffineElliott/MalcevTest.lean). A basis is specified by its rational Lie model, with flag condition $[X_i,X_j]\in\operatorname{span}\{X_l:l>\max(i,j)\}$, using indices starting at zero. In a Mal’cev basis with rational structure constants this model is the rational span of the basis. The logarithmic trajectory is a tuple of arbitrary real polynomials. The observable is in coordinates of the second kind, is invariant under right multiplication by integral points and has modulus at most one. For a left displacement with coordinates $t$ we allow a difference up to $T\sum_i|t_i|$. The right-invariant metric of Green and Tao gives this estimate since a single step has cost at most $\|t\|_\infty$. The supremum covers all such observables, even when only right periodicity is given. The statement uses global Mal’cev coordinates. It does not require a theorem in Lean about constructing an exponential chart on an abstract Lie group.

**Proof.**

1. [MalcevFiltration](../AffineElliott/MalcevFiltration.lean) assigns weight $(k+1)2^i$ to vector $i$. The first possible index of a bracket has weight at least the sum of the two weights. The first $k$ layers are the full space, so [MalcevOrbit](../AffineElliott/MalcevOrbit.lean) realizes all degree-$k$ logarithms, with no height condition on their real coefficients.
2. [MalcevCover](../AffineElliott/MalcevCover.lean) chooses $B$ polynomial in $T$ such that $B\mathbb Z^d$ in exponential coordinates is closed under BCH. After dividing the coordinates by $B$, the structure constants become $B c_{ij}^r$. The integral grid for this law is closed under both triangular changes of coordinates. Scaling back shows that the elements of this subgroup have integral coordinates of the second kind. Thus [MalcevQuotient](../AffineElliott/MalcevQuotient.lean) can lift the observable to the cover. The proof needs only the inclusion of lattices in this direction.
3. [MalcevLocal](../AffineElliott/MalcevLocal.lean) estimates the logarithm of $xy^{-1}$ near the identity by the right-invariant Riemannian distance from $x$ to $y$ times $T^{O(1)}$. The polynomial change of coordinates has a Lipschitz bound of the same form on the unit box. Outside the small ball the trivial difference bound $2$ suffices. [MalcevMetric](../AffineElliott/MalcevMetric.lean) descends this global estimate to the quotient.
4. [MalcevTransfer](../AffineElliott/MalcevTransfer.lean) pads the upper degree bound in smaller dimensions to get a common filtration length. It takes the maximum of the finitely many comparison constants $A_d\ge1$. A filtered bound at $P^\delta$ therefore gives a Mal’cev bound at $P^{\delta/\max_d A_d}$ with the same window, the same outer normalizing factor and the same values of the test. No approximation by a finite net of observables or trajectories occurs in this comparison.

The three versions `terminal_malcev`, `uniform_malcev` and `finite_malcev` use integral $P,Q,h$. Their proofs with the external nonvanishing theorem supplied are in [ElliottExtensions](../ElliottExtensions.lean).

## Real band starts and lengths

**Source and outcome.** Section 10, Lemma 10.2, p. 40. The ranges leave the integrality of $P,Q,h$ implicit. [RealTerminal](../AffineElliott/RealTerminal.lean) treats all three as real. With the coordinate convention above, this proves the power saving of the first edition. The result includes $j=0$, repeated primes in the ordered tuples, arbitrary subsets in the first band, and all primes in the second. [RealParameters](../AffineElliott/RealRanges.lean) uses $(\log X)^a$, $(\log Z)^2$, $(\log Z)^b$, $(\log X)^B$, $Q^{20}$ and $\exp(C(\log\log Z)^2)$ in the corresponding six inequalities. It takes $b\ge10^6$, $B\ge b$. The constants $a,b,B,C$ and the bound on the displacement of $\log Z$ from $\log X$ are fixed. The exponent is uniform over arrays satisfying the same prime and twist bounds.

**Rounding the two bands.** Replacing a real band by one with an integer start changes both the divisibility conditions and the normalizing mass. A loss of one prime can take the first mass below its required lower bound. [RoundBand](../AffineElliott/RoundBand.lean) rounds $P$ down. Only $2\lfloor P\rfloor+1$ can then disappear, since $2\lfloor P\rfloor$ is composite. If the mass falls below the cutoff, add any unused prime of the rounded band. One exists by the mass bound for the full band. Its reciprocal exceeds that of the lost prime. Rounding $Q$ up adds at most one prime. The symmetric differences have reciprocal masses at most $2/\lfloor P\rfloor$ and $1/\lceil Q\rceil$.

**First moments.** For a prime set $S$ of positive reciprocal mass $V_S$ consider
$$
D_S f(n)=V_S^{-1}\sum_{p\in S,\ p\mid n} f(n/p).
$$
If $\sum_{n\le N}|f(n)|\le A N$ for every positive integer $N$, the same bound holds for $D_S f$ by summing first over $p$. For $A=1$, replacing $S$ by $S'$ costs at most $2V_{S\triangle S'}/V_S$ in this bound, counting the change of normalization. [MarkContraction](../AffineElliott/MarkContraction.lean) and [MarkStability](../AffineElliott/MarkStability.lean) apply this argument to $D_{\mathcal P}^j D_{\mathcal Q}1$. Disjointness of the two bands gives exactly the product of the two marks, without any squarefree restriction. Telescoping gives a total cost at most $8(j+1)(\log\log Z)^5/P$.

**Sliding windows.** Enlarge the integral comparison length to $\lceil 2^{20}h\rceil$. This exceeds $\lceil Q\rceil^{20}$ and is at most $2^{21}h$. Extend the original test by zero. For each fixed offset the relevant integers are distinct and lie in $[1,3Z]$. Thus [MarkSliding](../AffineElliott/MarkSliding.lean) bounds the whole comparison after taking the separate suprema at every start. [WindowStability](../AffineElliott/WindowStability.lean) keeps $Zh$ in the original denominator. Only the inner sum over integers uses $\lceil h\rceil$.

**Loss in the exponent.** The integral theorem is used with $a/2,b,B+1,C+2^{21}$. If it gives $\delta$, [RoundSaving](../AffineElliott/RoundSaving.lean) takes $\eta=\min(\delta,1)/4$. With $T=P^\eta$ one has $T^2\le \lfloor P\rfloor^\delta$ and $4(\log\log Z)^5/P\le T^{-2}$ eventually. The factor $2^{21}(1+8(j+1))$ is eventually at most $T$. This proves the bound $1/T$ with an explicit choice of exponent relative to the integral estimate.

**Theorem names.** `LastBlock.terminal_real` is the sequence form. `LastBlock.uniform_real` chooses the saving exponent before the sequence. `LastBlock.finite_real` uses one row and one finite twist range. [ElliottExtensions](../ElliottExtensions.lean) supplies the proof of the nonvanishing input for each version. The quantitative refinement is independent of the weaker terminal estimate already sufficient for the main theorem.

## The same test class on integer arguments

**Source.** Theorem 10.1 and Lemma 11.3, pp. 38 and 47. The source describes a filtered class in those two results and bounds the polynomial degree of the logarithms in Lemma 10.2. The original Lean treatment of the first two results used `NativeWord`. [MalcevWords](../AffineElliott/MalcevWords.lean) now gives a common coordinate formulation of all three. For the first two the bound $T\ge e$ is fixed. Any smaller fixed bound is covered by enlarging it. There is no periodic multiplier in their suprema.

**Argument.** For every degree bound $k$ and dimension bound $m$, the same filtered degree $(k+1)2^{m+1}$ and one log complexity bound $C_{k,m}\log T$ suffice. [MalcevOrbit](../AffineElliott/MalcevOrbit.lean) evaluates the lifted logarithm on every integer, including negative arguments. [MalcevTest](../AffineElliott/MalcevTest.lean) then compares the observables on the entire integer orbit. This removes dependence on any particular window. In particular, the coefficients of the polynomials need no uniform bound. The rational structure constants, the basis, the test and the subinterval can all vary within the stated class.

* [LocalMalcev](../AffineElliott/LocalMalcev.lean) uses one inclusion for the whole supremum, then the average estimate of Theorem 10.1. There is no exchange of a limit with a supremum.
* [MarkedClass](../AffineElliott/MarkedClass.lean) handles even an arbitrary subclass of the native words. The supremum of the normalized absolute correlations, with zero adjoined, is lower semicontinuous in the input word. This follows by fixing one test that witnesses any strict lower bound. It also holds for uncountable subclasses. Composition with the weighted coordinates gives measurability and the native maximum gives an integrable majorant. [MarkedMalcev](../AffineElliott/MarkedMalcev.lean) includes the integrability assertion explicitly. The time interval of the law uses the half-open convention $(2P,5P]$. Its time marginal is absolutely continuous, so adjoining the other endpoint has no effect.

## Related papers of 16 December 2026

Three subsequent papers clarify which parts of the conclusion require bounds on the cutoffs. This comparison uses the public first editions on Zenodo. The following statements are reported as results of those papers. The present code and the ten challenges are for the [14 December paper](https://doi.org/10.5281/zenodo.25210647). No proof depends on any of the three subsequent papers.

1. [A uniform product criterion for weighted affine correlations of multiplicative functions](https://doi.org/10.5281/zenodo.25262839), Theorem 1.1. At every fixed $C>0$, a large correlation forces a bounded-height fit of the product of the multiplicative functions evaluated at the **same prime**. The distance is taken up to $\min(\min_j y_j,(\log X)^C)$. This is an unconditional product criterion. The principal inverse theorem in this repository concerns each function separately.
2. [Affine correlations with arbitrary weights on large prime factors](https://doi.org/10.5281/zenodo.25264716), Theorems 1.1 and 2.1, §18. Under Dirichlet GRH the inverse theorem there allows $\min_j y_j\to\infty$. Its formula for prescribed parameters assumes $\log y_j/\log\log X\to\infty$ except possibly at one site. Setting the multiplicative functions and twists equal to one in that formula addresses the unsigned observations. Two small cutoffs can spoil the formula. The statements `inverse` and `separate` retain the ranges described in the [README](../README.md).
3. [When do global twists detect local Gowers norms?](https://doi.org/10.5281/zenodo.25268529), Theorem 1.1. For a single site, detection by global twists at height $O((X/H)^s)$ has the sharp cutoff criterion $\log y/\log\log(10+X/H)\to\infty$ for a universal implication. The positive result there uses Dirichlet GRH, reduced to RH for zeta at order one. The profile in §7 of the present paper concerns a product on several affine forms with the original cutoffs.
4. [An inverse theorem for local affine correlations at arbitrary prime thresholds](https://doi.org/10.5281/zenodo.25276288), Theorems 1.1 and 2.2. Under Dirichlet GRH the implication from a large local norm to the simultaneous height bounds holds with just $\min_j y_j\to\infty$. The criterion there allows a choice of the cofactor weights. Theorem 7.2 here also evaluates the limiting profile with the given weights in the original range.

The comparison concerns scope and quantifiers. Extending the Lean proofs to the later papers is separate work.

## The sharp cost of changing the prime cutoff

**Source.** Corollary 1.2 and §5 of the first edition. With $L=\log X$, the cost of primes in $(X,Z]$ in squared distance is bounded trivially by twice their reciprocal mass. The leading coefficient can be reduced to one with bounded additive error. This reduction is uniform in $Z$ for a single choice of the approximating twist.

**Method.** Change the original height $t$ by at most $1/L$. The cost below $X$ stays bounded. Split larger primes into shells according to $\log p/L$. An integrated square bound and summation give one shift for which the oscillatory contributions are bounded at all endpoints. Partial shells cost a bounded amount in absolute value. [FrequencyBudget](../AffineElliott/FrequencyBudget.lean) makes the change separately at each $y_j$ in Theorem 1.1 and checks the moments. [MovingCutoff](../AffineElliott/MovingCutoff.lean) works directly with prefixes and one common $X$.

**Sharpness.** Set the function to zero above $X^2$ and on a fixed prime band. This enforces a distance test against every character and height while leaving a progression of positive density on which all factors equal one. [The proof](cutoffs.md) gives the exact condition, including the case of a bounded gap and the original choice $Z=AX^{k-1}$. The standalone registration statements keep their original ranges.

## Changing the interval in the marked inverse theorem

**Source.** End of §1, and the change of scale used in §8. [MarkedIntervals](../AffineElliott/MarkedIntervals.lean) derives `interval_inverse` on any interval of positive integers up to $CX$ for fixed $C\ge1$. The large sum is measured in units of $X$. The prime cutoffs and all the moments refer to the original $X$. No lower bound on the first integer is needed.

Apply the dyadic extraction to the summand multiplied by the indicator of the interval. Its intersection with the extracted piece is an interval at a scale $Y$ comparable with $X$ in terms of $C$ and $\delta$. The cutoffs $z_j=\min(y_j,Y)$ satisfy the bounds at $Y$ with exponent $\alpha/2$. Every marked value $F_j(n)$ agrees exactly with $f_j(S_{z_j}(n))F_j(R_{z_j}(n))$, including the zero convention. This keeps the row unchanged regardless of the values at prime powers. A conductor fit at $z_j$ gives a fit at $y_j$ with the same frequency since, when $z_j<y_j$, we have $y_j\le X\le Y^2$. The [transfer lemma](../AffineElliott/Cutoff.lean) adds at most eight to the squared distance. The written proof can use the smaller Mertens error. The inequalities $Y\le(C+1)X$ and $\ell<k$ allow the common new constant $\max(K+8,K(C+1)^k)$.

This argument concerns the simultaneous inverse implication only. In §8 the large quantity is a local norm. There the same identity for the new cofactor is used together with [local detection](../AffineElliott/PairCapture.lean), as detailed in the [revision notes](revisions.md).

## The two Haar errors have the same inverse-cutoff bound

The truncation in the proof of Theorem 7.2 requires two estimates. Write $P=UT$, where $U$ contains the periodic weight and the local factors up to $W$, and $T$ is the product over $W<p\le z$. Let $a$ be the product of the local means in that band. For $s\ge1$, write $D=2^s$ and let $M_s$ denote the normalized Haar cube moment of order $s$. The two conclusions are

$$
\left|M_s(P)-|a|^D M_s(U)\right| \le \frac{C_{s,k}}{W}
\qquad\text{and}\qquad
\left|M_s(P-aU)\right| \le \frac{C_{s,k}}{W}.
$$

The second bound controls the error of the row itself. The first only compares two numbers. Subtracting these numbers does not give the moment of the difference.

Here is the argument in the [finite group lemma](../AffineElliott/FibreCubes.lean). Keep the old variables $x$ and separate one coordinate $y$ by the Chinese remainder theorem. Suppose $|F(x,y)|,|G(x)|\le B$ and $\mathbb E_y|F(x,y)-G(x)|\le\delta$ for every $x$. A useful error term for induction on $s$ is

$$
e(F,G)=\mathbb E_x\big|\mathbb E_y F(x,y)-G(x)\big|.
$$

The cost of replacing $F$ by $G$ in the moment is at most $c_s(B)(\delta^2+e(F,G))$, with $c_0(B)=1$ and $c_{s+1}(B)=c_s(B^2)((2B)^2+1+2B)$. After one multiplicative difference the new uniform error is at most $2B\delta$. Average the new mean error over all shifts. The two linear terms cost at most $2B e(F,G)$. The product of two errors costs at most $\delta^2$ because $y$ and $y+h$ are independent uniform when $y,h$ are. When $G$ is the mean on each fibre, the original $e(F,G)$ vanishes.

[Prime by prime](../AffineElliott/ProductCubes.lean), apply the estimate with $B=2$ to $V(x)+B_1(x)T_p(y)$, with $|V|,|B_1|\le1$. This permits $V=0$ for the first bound and $V=-aU$ for the second. Each prime changes at most $k$ residue classes modulo $p$. Repeated roots are allowed. When $p$ does not divide any slope this gives $\delta\le4k/p$. [Summing the squares](../AffineElliott/HaarRate.lean) gives the common constant $C_{s,k}=16k^2 c_s(2)$. The last two rows are $aU$ and zero.

[ArithmeticReading](../AffineElliott/ArithmeticReading.lean) implements this split at every valuation cap. The period has all its prime factors at most $W$, each conductor is at most $W$ and $W\ge1$. [HaarBandRate](../AffineElliott/HaarBandRate.lean) then removes the cap for each fixed pair of cutoffs. Both `Fibre.Split.rate` and `Fibre.Split.centred_rate` use $s=d+1$. For the centred row the proof also identifies the limit of the complete quotient moments with the limit of the dyadic sample moments. The estimate is uniform in the upper cutoff. It concerns the complete Haar cube in the profile formula. The local maximal estimate still requires its own interval argument.

## Rebuilding on the stable Lean 4.37.0 release

The compiler revision is [8ace68f](https://github.com/leanprover/lean4/commit/8ace68f13a4e75a6379035dc8cb6366221ca8c1d) and the Mathlib revision is [b19a33d](https://github.com/leanprover-community/mathlib4/commit/b19a33db3379b26e9dd8e640ee93c4f0548fca0a). Starting without the previous project objects, we rebuilt the library, both sides of the comparison and both sets of unconditional statements. The final incremental run completed all five targets with no source changes during the run. See the [library inventory](library-axioms.json) and the [composition inventory](registration-axioms.json). The latter checks `New.grh` itself in addition to every unconditional wrapper and the ten targets.

The release changes the orientation of several coefficient and single-coordinate tests. This affected the elementary grid arguments as well as the imported proofs. Several kernel and image constructions on ideals now need the underlying ring map explicitly. In the cohomological proof of linear independence the two maps for passing a homogeneous solution through a kernel inclusion are specified at the point of use. For the additivity of a killing polynomial, [the proof](../AffineGRH/Lib/GaloisRep/Main/AllRanks.lean) uses additivity of evaluation, separately for the matrix and period conditions. These are changes to the proofs. The compared statements, permitted axioms and specification file are unchanged from the last release candidate.

[The isolated check](isolated-challenge.json) rebuilds the specification using the six direct Mathlib imports and Lean's initialization module, without importing any project proof. Its export agrees byte for byte with the one from the stable project. The [portable reproduction](../scripts/check_challenge.py) verifies the complete source list against the pinned revisions of the nine packages and the local toolchain sources. It assumes a trusted installation.
