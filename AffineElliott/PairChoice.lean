module

public import AffineElliott.WaveEnergy
public import AffineElliott.ReciprocalBand

/-! # A common choice of twist at all thresholds up to a fixed power of log X -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace RoughPair

variable {δ A : ℝ}

theorem small_band (M : ℕ) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, Returns X (opposite t) →
    ∀ m : ℕ, m ≤ M →
      ‖waveProduct stepSlope stepShift (log X) (opposite (m*t)) - 1‖ ≤ δ := by
  let C := localCost stepSlope stepShift
  have hc : 0 < C := localCost_pos step_forms
  filter_upwards [mertens_twice,loglog_grows.eventually_ge_atTop (4*π*C*M/δ),
    loglog_grows.eventually_ge_atTop 1,eventually_gt_atTop 1] with X hX hL hl hx t ht m hm
  have h₀ := zero_lt_one.trans_le hl
  have h := prod_change (primes (log X)) (f:=fun p =>
      primeMean stepSlope stepShift p (fun i => arch (-opposite (m*t) i)))
    (g:=fun _ => 1) (fun p hp => finiteMean_bound step_forms one_pos
      (mem_filter.mp hp).2.pos (Weight.unit 1)
      (fun i => valuation_based _ ((arch_phase _).2 _ (mem_filter.mp hp).2.pos)))
    (fun _ _ => norm_one.le)
  rw [prod_const_one] at h
  apply h.trans
  have he (p : ℕ) (hp : p ∈ primes (log X)) (i : Fin 2) :
      ‖arch (opposite (m*t) i) p - 1‖ ≤ M*returnError X := by
    have hi : opposite (m*t) i = m * opposite t i := by unfold opposite; split <;> ring
    rw [hi,arch_nat_mul]
    refine (pow_loss ((arch_phase _).2 _ (mem_filter.mp hp).2.pos).le _).trans ?_
    exact mul_le_mul (Nat.cast_le.mpr hm) (ht p (primes_mono (log_le_return hx hl) hp) i)
      (norm_nonneg _) (by positivity)
  calc
    _ ≤ C * (M*returnError X) * ∑ p ∈ primes (log X), 1/(p:ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      exact (prime_wave_loss step_forms (mem_filter.mp hp).2 (he p hp)).trans_eq
        (by unfold C; ring)
    _ ≤ C * (M*returnError X) * (2*log (log X)) :=
      mul_le_mul_of_nonneg_left (hX _ ((log_le_sub_one_of_pos (zero_lt_one.trans hx)).trans
        (by linarith))) (by unfold returnError; positivity)
    _ = 4*π*C*M / log (log X) := by unfold returnError; field_simp; ring
    _ ≤ δ := (div_le_iff₀ h₀).mpr (by linarith [(div_le_iff₀ hδ).mp hL])

/-- One twist controls both the small primes and the cost on the rest.
We can take the upper height to be any fixed power strictly above 1/4. -/
theorem select_wave (ha : 1 ≤ A) (hδ : 0 < δ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∃ t : ℝ, X^((1:ℝ)/4) ≤ t ∧ t ≤ X^(1/4+η) ∧
      ‖waveProduct stepSlope stepShift (log X) (opposite t) - 1‖ ≤ δ ∧
      cost (primes ((log X)^A) \ primes (log X)) t ≤ log A + 2*δ := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((log A+δ)/δ)
  have hg := (reciprocal_power_limit ha).comp tendsto_log_atTop
  have he := half_pos hη
  filter_upwards [many_returns he,small_band M hδ,tendsto_rpow_atTop he |>.eventually_ge_atTop M,
    hg.eventually (gt_mem_nhds (by linarith : log A < log A+δ)),eventually_gt_atTop 0]
    with X ht h₁ h₂ h₃ hx
  obtain ⟨u,hu,hv,hr⟩ := ht
  let P := primes ((log X)^A) \ primes (log X)
  have hP : (∑ p ∈ P, 1/(p:ℝ)) < log A + δ := h₃
  have hh : score P 0 < M*δ := by rw [score_zero]; exact hP.trans ((div_lt_iff₀ hδ).mp hM)
  obtain ⟨m,hm,hk,hs⟩ := exists_multiple P u hh
  have hp : 0 < u := (rpow_pos_of_pos hx _).trans_le hu
  refine ⟨m*u,hu.trans (le_mul_of_one_le_left hp.le (by exact_mod_cast hm)),?_,
    h₁ u (opposite_returns hr) m hk,?_⟩
  · have h := mul_le_mul ((Nat.cast_le (α:=ℝ)).mpr hk |>.trans h₂) hv hp.le
      (rpow_pos_of_pos hx _).le
    rwa [← rpow_add hx,show η/2 + (1/4+η/2) = 1/4+η by ring] at h
  change cost P (m*u) ≤ _
  rw [cost_eq]
  linarith

end RoughPair

end
end AffineElliott
end
