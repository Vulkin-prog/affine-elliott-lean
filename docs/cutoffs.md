# How much of a distance test can come from unseen primes?

This is an extension of Corollary 1.2 of the [first edition](https://doi.org/10.5281/zenodo.25210647). The frequency bound, the threshold for the squared distance and the range of moduli depend on a parameter $A$. We let the prime cutoff $Z$ vary independently. The test has to succeed at **one** site and can use just primitive characters. The statement also holds for all characters, as in the first edition.

## The exact condition

Fix the forms $a_jn+b_j$ of Theorem 1.1 and a positive period $M$. There is at least one form. Let $X$ and $Z$ tend to infinity along the same filter, with $A$ allowed to vary. Write

$$
\Delta_X(Z) = \log\left(\frac{\log\max(X,Z)}{\log X}\right).
$$

The cost is zero for $Z\le X$. A tuple qualifies if there is a $j$ such that for all tested $\chi\bmod q$, $1\le q\le A$, and all $|t|\le AX^{k-1}$,

$$
\mathcal D(f_j,\chi n^{it}; Z)^2\ \ge A .
$$

[`Frequency.Uniform` and `Frequency.criterion`](../AffineElliott/MovingCriterion.lean) say that the following are equivalent.

* For each $\eta>0$, eventually **all** qualifying tuples and all disk-valued weights of period $M$ give an absolute sum over $1\le n\le X$ at most $\eta X$. As usual we omit terms with nonpositive arguments.
* $A-\Delta_X(Z)\to+\infty$.

The predicate `H` selects the tested characters. Use `fun _ _ => True` for all characters or `fun _ χ => χ.IsPrimitive` for primitive characters. Every intermediate family is allowed. The normalization is by $X$. The uniformity concerns functions which may change at every index. This result concerns a different quantifier from the fixed-function conclusion of Corollary 1.3.

For instance, if $A\to\infty$ and $Z=X^{\exp(\lambda A)}$ with $\lambda\ge0$ fixed, the condition holds exactly for $\lambda<1$. Even an arbitrarily large **fixed** gap between $A$ and $\Delta_X(Z)$ is insufficient.

## A witness for the failure of the test

Let $A\le C+\Delta_X(Z)$ on a cofinal set. Choose $m\ge1$ with all forms positive at $m$, take $B\ge\max_j L_j(m)$ and choose a fixed $Y\ge B$ with reciprocal prime mass at least $C+3$ on $(B,Y]$. Use the same completely multiplicative function at every site. It is zero on primes in that band and above $X^2$, and one on all others.

* [`mask_lower`](../AffineElliott/CutoffSharp.lean) gives a squared distance at least $C+\Delta_X(Z)$ as soon as $Z\ge Y$ and $X$ is large. It works for all moduli, characters and real heights without size restrictions. The band above $X^2$ costs at least $\Delta_X(Z)-3$, uniformly even for $Z<X^2$.
* [`large_on_progression` and `obstruction`](../AffineElliott/MaskProgression.lean) use $Q=\prod_{p\le Y}p$. For $n=m+Qr\le X$, $r\ge0$, no form value has a prime factor in $(B,Y]$. Indeed its residue at $p$ is $L_j(m)$, an integer strictly between $0$ and $p$. All these form values are at most $X^2$ eventually. Hence the correlation with weight one is bounded below by $1/(8Q)$ in absolute mean. Positivity at the other points prevents cancellation.

This direction, `gap_of_uniform`, does not use the inverse theorem. It explains the hypothesis $Z\to\infty$. If $Z$ were bounded, a fixed large threshold could leave no qualifying tuples.

## Choosing the height before inspecting the cutoff

The first edition transfers a fit by comparing each prime separately. At a fixed twist the cost per unseen prime may be $2/p$. The improved cost after a small change of frequency has leading coefficient one.

[`Frequency.transfer`](../AffineElliott/TailTwist.lean) takes $f,\chi,t$ at a sufficiently large $X$. There is an $r$ with $|r-t|\le1/\log X$ for which the squared distance at $X$ increases by at most two and

$$
\left|\mathcal D(f,\chi n^{ir};Z)^2-
\mathcal D(f,\chi n^{ir};X)^2-\Delta_X(Z)\right|\le2658
\qquad (Z\ge X).
$$

The numerical constants keep the estimates transparent. They have not been optimized. Here is the estimate used to make a single choice for the entire half-line.

1. Put $L=\log X$, $v_p=\log p/L$, $a_p=f(p)\overline{\chi(p)}p^{-it}/p$ and $r=t-u/L$ with $u\in[0,1]$. The change below $X$ costs at most $L^{-1}\sum_{p\le X}(\log p)/p\le2$. The tail of the prime correlation has coefficients $a_p e^{iu v_p}$.
2. For $T=4^j$, $j\ge0$, take the shell $T^2<v_p\le16T^2$. [`shell_mass` and `shell_near`](../AffineElliott/PrimeShells.lean) give total absolute mass at most 32, and mass within frequency distance $T$ of any shell member at most $18/T$. For the latter bound, the first Mertens estimate puts at most $2TL+16$ logarithmically weighted mass in the window. Divide by $T^2L$.
3. [`energy`](../AffineElliott/BandEnergy.lean) integrates the square of the absolute value of the shell sum. The two-frequency integral is bounded by one on nearby pairs and by $2/T$ on the rest. Hence the mean square is at most $32(18+2\cdot32)/T=2624/T$.
4. [`simultaneous`](../AffineElliott/BandEnergy.lean) uses $x\le 2^{j-1}x^2+2^{-j-1}$ for the absolute value of the $j$th sum. The expectations of these upper bounds sum to at most 2625. The closed sets of choices achieving this bound for the first $n$ shells are nested and nonempty in $[0,1]$. An element of the intersection works for every $n$. An incomplete last shell costs at most 32. The resulting modulus bound 2657 leaves one unit for the uniform error in Mertens' reciprocal prime sum.

## From the fit to cancellation

[`prefix_tracks`](../AffineElliott/MovingCutoff.lean) starts with a large prefix, uses the dyadic inverse theorem and chooses a primitive character and a height $r$ at each site. With one constant $K$ depending only on the forms, period and requested accuracy, the conductor is at most $K$, $|r|\le K X^{k-1}$ and
$|\mathcal D(f,\chi n^{ir};Z)^2-\Delta_X(Z)|\le K$ simultaneously for every positive $Z$.

The contrapositive [`adaptive`](../AffineElliott/MovingCutoff.lean) even lets the witness cutoff depend on the proposed character and height. For the criterion, take the prescribed $Z$. If the gap exceeds $K$, a qualifying tuple cannot give a large mean. For Corollary 1.2, `penalty_bound` gives $\Delta_X(AX^{k-1})\le(A+k)/2$ for $X\ge e$, $A\ge1$. Thus [`uniform_varying`](../AffineElliott/MovingCutoff.lean) allows every $A\ge A_0$ once $X\ge X_0$, including $k=1$. This last inference is finite and does not require a divergent $Z$.

[`inverse_tracks`](../AffineElliott/FrequencyBudget.lean) also keeps all the moment bounds of the marked inverse theorem. Apply the shift separately at each $y_j$ and use that the change of the moment of order $\ell$ is at most $\sum_j|\beta_j^\ell|/\log y_j$. Here the cost for the $j$th distance is $\Delta_{y_j}(Z)$.

For the analytic input see the [proof map](proof-map.md). The [closed specializations](../ElliottExtensions.lean) supply that input from `New.grh`. These extensions belong to the library. The [ten registration statements](../ElliottChallenge.lean) retain the original, narrower varying-function statement.
