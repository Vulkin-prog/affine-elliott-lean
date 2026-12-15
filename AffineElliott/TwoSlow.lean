module

public import AffineElliott.NeighborWave

/-! # Two slowly growing thresholds, including every fixed power of log X -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {d : ℕ} {A η δ : ℝ}

theorem returnCut_le : ∀ᶠ X : ℝ in atTop, returnCut X ≤ (log X)^2 := by
  filter_upwards [loglog_grows.eventually_ge_atTop 1,eventually_gt_atTop 1] with X he hx
  rw [returnCut,pow_two]
  exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff.mpr ⟨zero_le_one.trans he,le_self_pow₀ he (by decide)⟩).trans (log_le_self (log_pos hx).le))
    (log_pos hx).le

theorem logPower_small (hA : 0 < A) :
    ∀ᶠ X : ℝ in atTop, (log X)^A ≤ X := by
  filter_upwards [loglog_power 1 (by norm_num : (0:ℝ)<1) A hA,
    eventually_gt_atTop 1] with X h hx
  rw [pow_one,rpow_one] at h
  rwa [← log_le_log_iff (rpow_pos_of_pos (log_pos hx) A) (zero_lt_one.trans hx),log_rpow (log_pos hx)]

/-- The two observation means use the whole prefix up to N. The joint
mean uses the dyadic interval [N,2N), with period one and weight one. -/
def pairError (N : ℕ) (y t : ℝ) :=
  neighborMean N y t - (waveTest t).mean N y * (waveTest (-t)).mean N y

def pairFloor (d : ℕ) := survival stepSlope stepShift d / 2

theorem pairFloor_pos (d : ℕ) : 0 < pairFloor d := by unfold pairFloor survival; positivity

/-- One frequency works at once for all cutoffs through the prescribed
power. For smaller cutoffs the correlation tends to one in the complex
plane. For the larger ones its modulus stays uniformly positive. -/
theorem simultaneous_failure (hd : 0 < d) (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∃ t : ℝ, (N:ℝ)^((1:ℝ)/4) ≤ t ∧ t ≤ (N:ℝ)^(1/4+η) ∧
      (∀ p ∈ primes (returnCut N), ‖arch t p-1‖ ≤ returnError N) ∧
      ∀ y : ℝ, 0 ≤ y → y ≤ (log N)^d →
      ‖(waveTest t).mean N y‖ ≤ δ ∧ ‖(waveTest (-t)).mean N y‖ ≤ δ ∧
      (y ≤ returnCut N → ‖neighborMean N y t - 1‖ ≤ δ) ∧
      pairFloor d ≤ ‖pairError N y t‖ := by
  let ε := min δ (pairFloor d)/2
  have hp := pairFloor_pos d
  have he : 0 < ε := by unfold ε; positivity
  have he₁ : 2*ε ≤ δ := by unfold ε; linarith [min_le_left δ (pairFloor d)]
  have he₂ : 2*ε ≤ pairFloor d := by unfold ε; linarith [min_le_right δ (pairFloor d)]
  have hA : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have h : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (many_returns (lt_min hη (by norm_num : (0:ℝ)<1/4))),
    h.eventually (waveProduct_near step_forms he),h.eventually (waveProduct_lower step_forms d),
    h.eventually (logPower_small hA),neighbor_formula hA he,marginal_small hA he,
    h.eventually_ge_atTop 1] with N ht hclose hlow hy hnear hmean hn
  obtain ⟨t,hl,hu,ht⟩ := ht
  have ht₀ := (rpow_pos_of_pos (zero_lt_one.trans_le hn) _).trans_le hl
  have ht₁ : |t| ≤ (N:ℝ)^((1:ℝ)/2) := by
    rw [abs_of_pos ht₀]
    exact hu.trans (rpow_le_rpow_of_exponent_le hn (by linarith [min_le_right η ((1:ℝ)/4)]))
  have ht₂ : |t| ≤ N := ht₁.trans ((rpow_le_rpow_of_exponent_le hn
    (by norm_num : (1:ℝ)/2 ≤ 1)).trans_eq (rpow_one _))
  refine ⟨t,hl,hu.trans (rpow_le_rpow_of_exponent_le hn
    (add_le_add_right (min_le_left _ _) _)),ht,?_⟩
  intro y hy₀ hy₁
  rw [rpow_natCast] at hy
  have hy' := hy₁.trans hy
  have hy₂ := hy₁.trans_eq (rpow_natCast (log N) d).symm
  have h₁ := hmean y hy₀ hy₂ t (by rwa [abs_of_pos ht₀]) ht₂
  have h₂ := hmean y hy₀ hy₂ (-t) (by rwa [abs_neg,abs_of_pos ht₀]) (by rwa [abs_neg])
  have h₃ := hnear y hy₀ hy₂ t ht₁
  have h₄ := opposite_returns ht
  refine ⟨h₁.trans (by linarith),h₂.trans (by linarith),fun ha => ?_,?_⟩
  · exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add h₃ (hclose y hy' ha _ h₄)).trans (by linarith))
  have h₅ := hlow y hy' hy₁ _ h₄
  have h₆ : ‖(waveTest t).mean N y * (waveTest (-t)).mean N y‖ ≤ ε := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Observation.mean_bound _ _ _)).trans h₁
  have h₇ := norm_le_norm_sub_add (neighborMean N y t)
    ((waveTest t).mean N y * (waveTest (-t)).mean N y)
  have h₈ := norm_sub_norm_le (waveProduct stepSlope stepShift y (opposite t)) (neighborMean N y t)
  rw [norm_sub_rev] at h₈
  unfold pairError pairFloor at *
  linarith only [h₅,h₆,h₇,h₈,h₃,he₂]

/-- The counterexample of §6 at the full stated range. -/
theorem two_slow (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∃ t : ℝ, (N:ℝ)^((1:ℝ)/4) ≤ t ∧ t ≤ (N:ℝ)^(1/4+η) ∧
      ∀ y : ℝ, 0 ≤ y → y ≤ log N * √(log (log N)) →
      ‖(waveTest t).mean N y‖ ≤ δ ∧ ‖(waveTest (-t)).mean N y‖ ≤ δ ∧
      ‖neighborMean N y t - 1‖ ≤ δ := by
  filter_upwards [simultaneous_failure (d:=2) (by decide) hη hδ,
    tendsto_natCast_atTop_atTop.eventually returnCut_le] with N h hc
  obtain ⟨t,hl,hu,_,he⟩ := h
  refine ⟨t,hl,hu,fun y hy hy' => ?_⟩
  obtain ⟨h₁,h₂,h₃,_⟩ := he y hy (hy'.trans hc)
  exact ⟨h₁,h₂,h₃ hy'⟩

/-- For each fixed real exponent A>0 the product-test error can be bounded
away from zero on the entire range 1 ≤ y ≤ (log N)^A. -/
theorem polylog_failure (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∃ t : ℝ,
      ∀ y : ℝ, 1 ≤ y → y ≤ (log N)^A →
      ‖(waveTest t).mean N y‖ ≤ δ ∧ ‖(waveTest (-t)).mean N y‖ ≤ δ ∧
      c ≤ ‖pairError N y t‖ := by
  let d := ⌈A⌉₊
  have hd : 0 < d := Nat.ceil_pos.mpr hA
  refine ⟨pairFloor d,pairFloor_pos _,fun δ hδ => ?_⟩
  filter_upwards [simultaneous_failure hd one_pos hδ,
    tendsto_natCast_atTop_atTop.eventually (tendsto_log_atTop.eventually_ge_atTop 1)] with N h hl
  obtain ⟨t,_,_,_,he⟩ := h
  refine ⟨t,fun y hy hy' => ?_⟩
  have h₀ : y ≤ (log N)^d := hy'.trans ((rpow_le_rpow_of_exponent_le hl (Nat.le_ceil _)).trans_eq
    (rpow_natCast _ d))
  obtain ⟨h₁,h₂,_,h₃⟩ := he y (zero_le_one.trans hy) h₀
  exact ⟨h₁,h₂,h₃⟩

end
end AffineElliott
end
