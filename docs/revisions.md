# What changes in the arguments

These notes refer to the [first edition of 14 December 2026](https://doi.org/10.5281/zenodo.25210647). The [proof map](proof-map.md) gives the Lean statements and the [research log](findings.md) gives the derivations. Here are the changes that matter when using the paper. A new proof of an existing conclusion is listed separately from a stronger conclusion.

## Points to make explicit

### The interval convention at the end of Section 1

For Theorem 1.1 a common scale suffices even when the interval runs anywhere in $[1,CX]$, for fixed $C\ge1$. [The marked interval proof](findings.md#changing-the-interval-in-the-marked-inverse-theorem) restricts the summand, selects a dyadic piece, and uses the original marked function as a new cofactor test. The lower exponent can be halved on that piece. One list of twisting frequencies satisfies the conclusion with the original cutoffs and the moment bounds at $X$.

### The prime cutoff in the application of Section 8

In the proof of Theorem 8.1, after choosing two fixed distinct primes $p<q$, the common preimage $I$ under $n_p(x)=px+(p-1)\beta_0$ and $n_q(x)=qx+(q-1)\beta_0$ has size comparable to $X$. In the first edition the argument then appeals to Theorem 7.1 on this interval. Transferring the interval alone leaves two issues. Its endpoints need not have ratio two, and an old prime cutoff can exceed the new base.

Use $Y=2X/(p+q)$. The strict inequalities $2/(p+q)<1/p$ and $2/q<4/(p+q)$ absorb the bounded endpoint shifts. Thus $I\subset[Y,2Y]$ for large $X$. Use the **local** theorem with $H$ the number of integers in $I$ and the same interval at all its starting points. These points have positive relative density and $Y/H$ is bounded. Use $y'_j=\min(y_j,Y)$ on the two copies of each site. The lower bound at $Y$ is preserved. When clipping a cutoff, use the entire old site function $F_j$ as the new test on the rough part. The resulting site function is unchanged by multiplicativity on coprime factors. Returning to the old cutoff costs at most $2\sum_{Y<p'\le X}1/p'=o(1)$ in squared distance, since $p,q$ are fixed.

The [formal argument](../AffineElliott/FastCapture.lean) keeps track of the simultaneous fits. For the preceding two-prime reduction, [PrimeCubes](../AffineElliott/PrimeCubes.lean) works directly on the cyclic group after restricting to the common support.

### The range of the strong test

The height window in Corollary 1.3 grows with the cutoff. Its divergence for each character cannot be reduced to a statement about every *fixed* height. The [two-cutoff comparison](findings.md#asymptotic-elliott-with-two-cutoffs) also distinguishes two orders of quantification in Corollary 1.2. At prime cutoff $AX^{k-1}$ we take $A$ large and fixed, then $X$ sufficiently large. With the distance measured at $X$, we get the simultaneous range $X\ge A\ge A_0$, including a single site. The latter is the version used for KMT Conjecture 2.12. The lemma on [repeated shifts](../AffineElliott/RepeatedShift.lean) explains why distinct shifts matter even for the unweighted fixed-function conclusion.

### Parameters in Lemma 10.2

The same exponent works for all allowed bases, band starts, lengths and prime sets once the range constants, the control exponents, the number of marks and the dimension and degree bounds are fixed. The test and the interval may depend on the integer $u$ before the average over $u$ is taken. The conclusion bounds this **average**. [RealTerminal](../AffineElliott/RealTerminal.lean) keeps the denominator $Zh$ also for real $P,Q,h$. The [coordinate argument](findings.md#from-malcev-coordinates-to-the-filtered-bound) explains how to use arbitrary polynomials of bounded degree in the logarithm with a fixed rational Mal'cev basis. It starts with the global coordinates. Constructing those coordinates on an abstract Lie group is outside this formulation.

## Strengthenings

| Source | Additional conclusion | Where to check |
|---|---|---|
| Corollary 1.2 and §5 | The first edition fixes $A$ before sending $X$ to infinity. For $Z=AX^{k-1}$ the conclusion is uniform for all $A\ge A_0$ once $X\ge X_0$, even for $k=1$. With a separate prime cutoff $Z\to\infty$, uniform cancellation for the qualifying tuples is equivalent to $A-\log(\log\max(X,Z)/\log X)\to+\infty$. | [Exact criterion, proof and obstruction](cutoffs.md) |
| Corollaries 1.2–1.3 | Allow a bounded periodic multiplier of fixed period. In the logarithmic version, freeze the other functions and the multiplier separately for each window. Only the harmonic mass has to diverge. | [Corrected Elliott](findings.md#both-parts-of-the-corrected-elliott-conjecture) |
| Corollary 1.3 | At fixed conductor one can vary the inducing modulus without bound. The exact minimum explains the factor two in passing back to the primitive twist. | [InducedDistance](../AffineElliott/InducedDistance.lean) |
| Corollary 1.3 | With a prime bias of modulus at least a positive multiple of $\sqrt{\log\log X}$ at one fixed twist at **every** large cutoff, divergence from that twist characterizes the strong condition. | [PersistentBias](../AffineElliott/PersistentBias.lean), [example](../AffineElliott/BiasExample.lean) |
| Theorem 1.4 | At every sufficiently large integer $N$ one pair of tests gives discrepancy at least $1/\max(1,A)^2-\varepsilon$ for **all** pairs $1\le y_1,y_2\le(\log N)^A$. Each marginal has modulus at most $\varepsilon$. | [IndependentCuts](../AffineElliott/IndependentCuts.lean), [later comparison](https://doi.org/10.5281/zenodo.25212956) |
| Proposition 2.1 | A finite inverse criterion works with a fixed list of prime identities at the other sites. There is also a version allowing small errors in the identities. | [Criterion](findings.md#a-finite-inverse-criterion-for-a-single-array), [errors](findings.md#allowing-errors-in-the-prime-identities) |
| Corollary 6.1 | A direct proof for a single integer gives an explicit Lipschitz bound before passing to the joint law. | [Billingsley](../AffineElliott/Billingsley.lean) |
| Theorem 7.2 | The matching height can be detected on every allowed short block. Bounded conductor does not produce a uniformly smaller order, including at one site. | [Sharpness](../AffineElliott/Sharpness.lean) |

## Alternative proofs and simplifications

* **Proposition 2.2.** [Prediction](../AffineElliott/Prediction.lean) uses four letters with a small tilt. The score pays a quadratic error. This gives a finite argument without conditioning on cells of small limiting probability.
* **Theorem 4.1 and the recovery in Section 5.** Choose unit phases as the two endpoints of a chord with midpoint $a=f(p)$. Either endpoint $u$ satisfies $\Re(u\overline a)=|a|^2$. For any $|v|\le1$, $1-\Re(u\overline v)\le 2(1-\Re(a\overline v))$ by adding the two nonnegative deficits. The cost bound is now deterministic for every realization. The expectation still recovers the original prime value.
* **Lemma 5.1.** The direct proof uses the Weil estimate when the largest exponent is one. After factoring out the leading coefficient, [Wu, Lemma 3.2](https://arxiv.org/pdf/2609.29653v1#page=5) gives the needed bound in terms of the number of distinct roots. The [second proof](../AffineElliott/AllConductors.lean) uses the first inverse step at a polynomial scale in a prime power and separation of characters. This route uses the explicit Dirichlet nonvanishing input.
* **Theorem 7.2.** The local profile needs a qualitative tail estimate. A [second sampling scale](../AffineElliott/HaarTail.lean) gives this estimate even for a very slowly growing cutoff. The [finite argument](../AffineElliott/HaarRate.lean) controls a moment by the square of a one-coordinate error plus its mean bias. For the [arithmetic factors](../AffineElliott/HaarBandRate.lean), [one bound](findings.md#the-two-haar-errors-have-the-same-inverse-cutoff-bound) of order $1/W$ controls the full Haar moment difference and the Haar moment of the centered row. The constant is independent of the upper cutoff and of collisions between roots modulo primes above $W$.
* **Theorem 10.1 and Lemma 10.2.** [The smaller saving](findings.md#stretched-exponential-saving-for-the-full-terminal-class) at $T=\exp((\log P)^\sigma)$ already suffices in the filtered iteration. [The power proof](findings.md#a-power-saving-for-all-filtered-tests) reaches $T=P^\eta$ and includes the noncommutative case. For $0<\sigma<1$ these bounds have different rates and different allowed test complexities.
* **Section 11.** The formal proof passes to real projections before recovering complex moments. The conditional expectations of the final complex law then follow as consequences. The [research log](findings.md#recovery-of-complex-moments) records which dilation identities have to survive the projection.

## Scope of certification

The library presents the Dirichlet half-plane condition as an explicit input. A separate compilation in the same project proves it and supplies it to the analytic theorems. The [ten comparison targets](../ElliottSolution.lean) form a selection from this development. The other proofs remain individually accessible by the [proof map](proof-map.md). The [later comparisons](findings.md#related-papers-of-16-december-2026) do not enter the proof chain. An axiom check and a comparison between two Lean statements cannot by themselves certify agreement with the prose.
