# How the ten statements use the library

The [solution](../ElliottSolution.lean) supplies [the proof of Dirichlet nonvanishing](../AffineGRH/New/Reduction/OneSidedBound.lean) directly in eight proofs. The height bound uses the translation parameters and linear algebra. The obstruction with two slow cutoffs is obtained by constructing the tests. Neither of those two proofs calls `New.grh`.

Select a theorem in the first column to see its exact statement and proof. The next column gives the directly cited public theorems in [the library](library-axioms.json). The last column counts distinct named library theorems reachable from each target. The rows overlap.

| Compared statement | Direct public theorems | Calls `New.grh` | Reachable theorems |
|---|---|:---:|---:|
| [`inverse`](../ElliottSolution.lean#L24) | [`simultaneous_inverse`](../AffineElliott/Inverse.lean#L40) | Yes | 831 |
| [`heights`](../ElliottSolution.lean#L29) | [`amplification_ge`](../AffineElliott/Height.lean#L20), [`height_bound`](../AffineElliott/Height.lean#L35) | No | 3 |
| [`varying`](../ElliottSolution.lean#L36) | [`varying_functions`](../AffineElliott/Inverse.lean#L45) | Yes | 844 |
| [`asymptotic`](../ElliottSolution.lean#L47) | [`kmt_elliott`](../AffineElliott/AsymptoticElliott.lean#L90) | Yes | 846 |
| [`corrected`](../ElliottSolution.lean#L60) | [`corrected_elliott`](../AffineElliott/CorrectedElliott.lean#L44) | Yes | 860 |
| [`ordinary`](../ElliottSolution.lean#L76) | [`elliott_ordinary`](../AffineElliott/Inverse.lean#L55) | Yes | 847 |
| [`logarithmic`](../ElliottSolution.lean#L87) | [`elliott_log`](../AffineElliott/Inverse.lean#L66) | Yes | 855 |
| [`separate`](../ElliottSolution.lean#L100) | [`separate_observations`](../AffineElliott/Separate.lean#L66) | Yes | 585 |
| [`two_slow`](../ElliottSolution.lean#L112) | [`independent_cutoffs`](../AffineElliott/IndependentCuts.lean#L35) | No | 377 |
| [`prime_bias`](../ElliottSolution.lean#L126) | [`prime_bias_criterion`](../AffineElliott/PersistentBias.lean#L96) | Yes | 79 |

Together these statements reach **1,097** distinct named theorems in the analytic library. The proof of Dirichlet nonvanishing is counted separately from that library.

## Reading the proof of the corrected conjecture

The fixed-shift theorem uses ordinary and logarithmic cancellation. The two branches meet at the inverse theorem. The following paths show where to enter the proof, starting with [the statement corresponding to both parts of Conjecture 1.3](../ElliottChallenge.lean). Each arrow is a direct dependency in Lean. The starting point of each row after the first occurs on a previous row.

* **Ordinary averages.** [`corrected`](../ElliottSolution.lean#L60) → [`corrected_elliott`](../AffineElliott/CorrectedElliott.lean#L44) → [`elliott_ordinary`](../AffineElliott/Inverse.lean#L55) → [`inverse_at`](../AffineElliott/Inverse.lean#L20)
* **Harmonic averages.** [`corrected_elliott`](../AffineElliott/CorrectedElliott.lean#L44) → [`elliott_log`](../AffineElliott/Inverse.lean#L66) → [`inverse_at`](../AffineElliott/Inverse.lean#L20)
* **Magnitudes.** [`inverse_at`](../AffineElliott/Inverse.lean#L20) → [`large_realization`](../AffineElliott/LargeRealization.lean#L51) → [`joint_deficit`](../AffineElliott/LargeRealization.lean#L35) → [`deficit_prefix`](../AffineElliott/Deficit.lean#L68) → [`large_smooth_inverse`](../AffineElliott/SingleInverse.lean#L45) → [`complete_halasz`](../AffineElliott/Halasz.lean#L84)
* **Phases.** [`inverse_at`](../AffineElliott/Inverse.lean#L20) → [`phase_inverse`](../AffineElliott/PhaseInverse.lean#L50) → [`phase_reduction`](../AffineElliott/PhaseReduction.lean#L42) → [`large_model`](../AffineElliott/LargeModel.lean#L68)
* **Separation of the phases.** [`phase_inverse`](../AffineElliott/PhaseInverse.lean#L50) → [`model_separation`](../AffineElliott/PhaseInverse.lean#L44)
* **Initial fits.** [`large_model`](../AffineElliott/LargeModel.lean#L68) → [`weak_phase_inverse`](../AffineElliott/WeakInverse.lean#L61) → [`PhaseInstance.fits`](../AffineElliott/WeakInverse.lean#L28) → [`joint_vanish`](../AffineElliott/Joint.lean#L45) → [`distinguished_sampling`](../AffineElliott/Sampling.lean#L48)
* **Replacement.** [`large_model`](../AffineElliott/LargeModel.lean#L68) → [`phase_replacement_uniform`](../AffineElliott/Replacement.lean#L64) → [`phase_replacement`](../AffineElliott/Replacement.lean#L42)
* **Subtraction.** [`phase_replacement`](../AffineElliott/Replacement.lean#L42) → [`subtraction_control`](../AffineElliott/Subtraction.lean#L96) → [`subtraction_estimate`](../AffineElliott/Subtraction.lean#L28)
* **Array estimate.** [`phase_replacement`](../AffineElliott/Replacement.lean#L42) → [`ArrayLimit.prefix`](../AffineElliott/OneArray.lean#L81) → [`ArrayLimit.mixed`](../AffineElliott/OneArray.lean#L47) → [`mixed_arrays`](../AffineElliott/MixedArrays.lean#L72)

For instance, the replacement step uses a mixed version of the array estimate. This is why one reaches the argument of Proposition 2.1 through [the mixed estimate](../AffineElliott/MixedArrays.lean) even though the one-array statement itself is absent from the list below. The ordinary and harmonic branches use the pointwise inverse theorem `inverse_at`. The separate entry `inverse` in the table above calls its simultaneous version.

## Relation to the 27 numbered results

A number appears below if at least one public theorem listed for it in the [proof map](proof-map.md) occurs on a dependency path. Several formal statements may correspond to one numbered result. A path can reach an auxiliary part of a result without calling its final formulation. Alternative derivations and examples can be checked in the library without being used by any of the ten proofs.

* [`inverse`](../ElliottSolution.lean#L24) reaches 1.1, 2.2, 3.2, 5.1.
* [`heights`](../ElliottSolution.lean#L29) reaches 1.1.
* [`varying`](../ElliottSolution.lean#L36) reaches 1.1, 1.2, 2.2, 3.2, 5.1.
* [`asymptotic`](../ElliottSolution.lean#L47) reaches 1.1, 1.2, 2.2, 3.2, 5.1.
* [`corrected`](../ElliottSolution.lean#L60) reaches 1.1, 1.3, 2.2, 3.2, 5.1.
* [`ordinary`](../ElliottSolution.lean#L76) reaches 1.1, 1.3, 2.2, 3.2, 5.1.
* [`logarithmic`](../ElliottSolution.lean#L87) reaches 1.1, 1.3, 2.2, 3.2, 5.1.
* [`separate`](../ElliottSolution.lean#L100) reaches 1.4, 2.2, 3.1, 3.2.
* [`two_slow`](../ElliottSolution.lean#L112) reaches 1.1, 1.4.
* [`prime_bias`](../ElliottSolution.lean#L126) reaches no indexed endpoint.

## Reproducing the graph

After `lake build ElliottSolution`, run `python3 scripts/check_routes.py --check` in a trusted checkout. The [script](../scripts/check_routes.py) reads the private kernel data for each declaration and follows the constants in its type and value, including any local helper declarations. It retains the modules `ElliottSolution` and `AffineElliott.*` and the particular external endpoint `New.grh`. The traversal stops at all other library boundaries. It omits no such boundaries from the [kernel checks](comparison.md), which are separate.

These are dependencies of the chosen proofs. Other proofs might use different ingredients. Counts exclude private helpers and imported libraries. They give no estimate of difficulty, originality or the minimum assumptions of the statements.
