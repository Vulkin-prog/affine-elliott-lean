# Research log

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
5. The default proof uses the explicit half-plane hypothesis in `ErdosGRH.Bridge.Defs`. The [optional application](../scripts/grh/PrimeSums.lean.in) fills precisely that hypothesis with `New.grh`. Lean checked the resulting theorem `prime_sums_unconditional` with no hypothesis about zeros and [only the usual axioms](prime-unconditional.json). This additional verification concerns the prime estimate. Proposition 2.1 and Theorem 1.1 remain open here.
