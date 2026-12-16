module

public import AffineElliott.PairChoice
public import AffineElliott.PairSurvival
public import AffineElliott.ProductFailure

/-! # An inverse-square discrepancy for any fixed power of the logarithm -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace RoughPair

variable {A δ ε L : ℝ}

theorem discount (ha : 1 ≤ A) (hd : 0 ≤ δ) :
    1/A^2 - 5*δ ≤ exp (-(2*log A + 5*δ)) := by
  have ha' := zero_lt_one.trans_le ha
  have hu : 1/A^2 ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (one_le_pow₀ ha) |>.trans_eq (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (-(5*δ))) (by positivity : 0 ≤ 1/A^2)
  have h₂ := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 5*δ)
  rw [neg_add,exp_add,exp_neg (2*log A),two_mul,exp_add,exp_log ha',← sq,← one_div]
  linarith

theorem assemble (ha : 1 ≤ A) (hd : 0 < δ) (hl : 16 ≤ L)
    (ht : 132 / (⌊L⌋₊:ℝ) ≤ δ) {t : ℝ}
    (hs : ‖waveProduct stepSlope stepShift L (opposite t) - 1‖ ≤ δ)
    (hc : cost (primes (L^A) \ primes L) t ≤ log A + 2*δ) :
    1/A^2 - 6*δ ≤ ‖waveProduct stepSlope stepShift (L^A) (opposite t)‖ := by
  have hh : L ≤ L^A := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L) ha
  have h₁ : exp (-(2*log A + 5*δ)) ≤ ‖∏ p ∈ primes (L^A) \ primes L, pairFactor p t‖ :=
    (Real.exp_le_exp.mpr (by linarith)).trans (band_product hl _ _)
  have h₂ := norm_sub_norm_le (1:ℂ) (waveProduct stepSlope stepShift L (opposite t))
  rw [norm_one,norm_sub_rev] at h₂
  have h₃ : exp (-(2*log A + 5*δ)) ≤ 1 := exp_le_one_iff.mpr (by linarith [log_nonneg ha])
  rw [waveProduct,← prod_sdiff (primes_mono hh),norm_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  change _ ≤ _ * ‖waveProduct stepSlope stepShift L (opposite t)‖
  linarith only [mul_le_mul_of_nonneg_right (h₂.trans hs) (exp_pos (-(2*log A + 5*δ))).le,
    mul_le_mul_of_nonneg_left h₃ hd.le,discount ha hd.le]

/-- Both marginal means are negligible, uniformly over the whole range.
The same frequency at a given scale witnesses every discrepancy. -/
theorem inverse_square_gap (ha : 1 ≤ A) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ t : ℝ, (N:ℝ)^((1:ℝ)/4) ≤ t ∧ t ≤ (N:ℝ)^((1:ℝ)/2) ∧
      ∀ y : ℝ, 0 ≤ y → y ≤ (log N)^A →
      ‖(waveTest t).mean N y‖ ≤ ε ∧ ‖(waveTest (-t)).mean N y‖ ≤ ε ∧
      1/A^2 - ε ≤ ‖pairError N y t‖ := by
  let δ := ε/8
  have hd : 0 < δ := by unfold δ; positivity
  have ha' : 0 < A := zero_lt_one.trans_le ha
  have h : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ := tendsto_log_atTop.comp h
  have h₂ : Tendsto (fun n : ℕ => (⌊log n⌋₊:ℝ)) atTop atTop :=
    h.comp (tendsto_nat_floor_atTop.comp h₁)
  filter_upwards [h.eventually (select_wave ha hd (by norm_num : (0:ℝ) < 1/4)),
    h₁.eventually_ge_atTop 16,h₂.eventually_ge_atTop (132/δ),neighbor_formula ha' hd,
    marginal_small ha' hd,h.eventually_ge_atTop 1] with N hN hl ht hnear hmean hn
  obtain ⟨t,hlow,hup,hs,hc⟩ := hN
  rw [show (1:ℝ)/4+1/4 = 1/2 by norm_num] at hup
  change 16 ≤ log (N:ℝ) at hl
  have hf : 0 < (⌊log N⌋₊:ℝ) := (by positivity : 0 < 132/δ).trans_le ht
  have hb := assemble ha hd hl ((div_le_iff₀ hf).mpr
    (by linarith only [(div_le_iff₀ hd).mp ht])) hs hc
  have ht₀ := (rpow_pos_of_pos (zero_lt_one.trans_le hn) _).trans_le hlow
  have ht₁ : |t| ≤ (N:ℝ)^((1:ℝ)/2) := by rwa [abs_of_pos ht₀]
  have ht₂ := ht₁.trans ((rpow_le_rpow_of_exponent_le hn
    (by norm_num : (1:ℝ)/2 ≤ 1)).trans_eq (rpow_one _))
  refine ⟨t,hlow,hup,?_⟩
  intro y hy hu
  have hm₁ := hmean y hy hu t (by rwa [abs_of_pos ht₀]) ht₂
  have hm₂ := hmean y hy hu (-t) (by rwa [abs_neg,abs_of_pos ht₀]) (by rwa [abs_neg])
  have h₃ := hnear y hy hu t ht₁
  have h₄ := hb.trans (wave_antitone hu t)
  have h₅ : ‖(waveTest t).mean N y * (waveTest (-t)).mean N y‖ ≤ δ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Observation.mean_bound _ _ _)).trans hm₁
  have h₆ := norm_le_norm_sub_add (neighborMean N y t)
    ((waveTest t).mean N y * (waveTest (-t)).mean N y)
  have h₇ := norm_sub_norm_le (waveProduct stepSlope stepShift y (opposite t)) (neighborMean N y t)
  rw [norm_sub_rev] at h₇
  have h₈ : 8*δ = ε := by unfold δ; ring
  refine ⟨hm₁.trans (by linarith),hm₂.trans (by linarith),?_⟩
  unfold pairError
  linarith only [h₃,h₄,h₅,h₆,h₇,h₈]

end RoughPair

/-- For consecutive integers the two separate tests can be chosen
simultaneously for all cutoffs up to any given power of log N. -/
theorem inverse_square_failure {A ε : ℝ} (_hA : 0 < A) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ B : Fin 2 → Observation,
      ∀ y : ℝ, 1 ≤ y → y ≤ (log N)^A →
      (∀ j, ‖(B j).mean N y‖ ≤ ε) ∧
      1/(max 1 A)^2 - ε ≤
      ‖joint stepSlope stepShift (fun l => (B l).value y) (fun _ => 1) (Ico N (N+N)) / (N:ℂ) -
        ((2*(N:ℝ)-N:ℝ):ℂ)/(N:ℂ) * cycle 1 (fun _ => 1) *
        (∏ l, (B l).mean N y)‖ := by
  filter_upwards [RoughPair.inverse_square_gap (le_max_left 1 A) he,
    tendsto_natCast_atTop_atTop.eventually (tendsto_log_atTop.eventually_ge_atTop 1),
    eventually_gt_atTop 0] with N h hl hn
  obtain ⟨t,_,_,ht⟩ := h
  refine ⟨fun j => waveTest (opposite t j),fun y hy hu => ?_⟩
  have h₁ := ht y (zero_le_one.trans hy) (hu.trans (rpow_le_rpow_of_exponent_le hl
    (le_max_right _ _)))
  rw [← pairError_eq hn]
  refine ⟨fun j => ?_,h₁.2.2⟩
  dsimp only [opposite]
  split
  · exact h₁.1
  · exact h₁.2.1

end
end AffineElliott
end
