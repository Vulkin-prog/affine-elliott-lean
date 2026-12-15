module

public import AffineElliott.Moebius

/-! # Transferring a mean estimate through a finite divisor sum -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {x x' y t ε δ : ℝ} {g h : ℕ → ℂ} {S T : Finset ℕ}

/-- Contribution of a fixed outer divisor to a twisted mean. -/
def outerTerm (g h : ℕ → ℂ) (t x : ℝ) (d : ℕ) :=
  g d / d * arch t d * tmean t (x/d) h

theorem outer_norm (g h : ℕ → ℂ) (t x : ℝ) {d : ℕ} (hd : 0 < d) :
    ‖outerTerm g h t x d‖ = ‖g d‖/d * ‖tmean t (x/d) h‖ := by
  rw [outerTerm,norm_mul,norm_mul,norm_div,Complex.norm_natCast,(arch_phase _).2 d hd,mul_one]

theorem outer_bound (t : ℝ) (hx : 0 < x) {d : ℕ} (hd : 0 < d)
    (hh : ∀ n, 0 < n → ‖h n‖ ≤ 1) :
    ‖outerTerm g h t x d‖ ≤ ‖g d‖/d := by
  rw [outer_norm _ _ _ _ hd]
  exact mul_le_of_le_one_right (by positivity) (tmean_bound _ (by positivity) hh)

theorem outer_drift (hx : 0 < x) {d : ℕ} (hd : 0 < d)
    (he : ‖tmean t (x/d) h - waveAverage t (x/d) * tmean 0 (x'/d) h‖ ≤ ε) :
    ‖outerTerm g h t x d - waveAverage t x * outerTerm g h 0 x' d‖ ≤ ‖g d‖/d * ε := by
  have e : outerTerm g h t x d - waveAverage t x * outerTerm g h 0 x' d =
      (g d / d * arch t d) *
      (tmean t (x/d) h - waveAverage t (x/d) * tmean 0 (x'/d) h) := by
    simp only [outerTerm,show arch 0 d = 1 by simp [arch],mul_one,mul_sub]
    rw [← mul_assoc _ (waveAverage t (x/d)),mul_assoc _ (arch t d) (waveAverage t (x/d)),wave_scale _ hd hx]
    ring
  rw [e,norm_mul,norm_mul,norm_div,Complex.norm_natCast,(arch_phase _).2 _ hd,mul_one]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem compare_main (hx : 0 < x)
    (he : ∀ d ∈ T, 0 < d ∧ ‖tmean t (x/d) h - waveAverage t (x/d) * tmean 0 (x'/d) h‖ ≤ ε) :
    ‖(∑ d ∈ T, outerTerm g h t x d) - waveAverage t x * ∑ d ∈ T, outerTerm g h 0 x' d‖ ≤
      (∑ d ∈ T, ‖g d‖/d) * ε := by
  rw [mul_sum,← sum_sub_distrib,sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun d hd => outer_drift hx (he d hd).1 (he d hd).2)

theorem sum_restrict {f : ℕ → ℂ} (h : T ⊆ S) :
    ‖(∑ d ∈ S, f d) - ∑ d ∈ T, f d‖ ≤ ∑ d ∈ S \ T, ‖f d‖ := by
  rw [← sum_sdiff_eq_sub h]
  exact norm_sum_le _ _

theorem compare_three {a b c d z : ℂ} {δ' : ℝ} (hz : ‖z‖ ≤ 1)
    (ha : ‖a-b‖ ≤ δ) (hb : ‖b-z*c‖ ≤ ε) (hc : ‖d-c‖ ≤ δ') :
    ‖a-z*d‖ ≤ δ + ε + δ' := by
  have hd : ‖z*c-z*d‖ ≤ δ' := by
    rw [← mul_sub,norm_mul,norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hc
  rw [show a-z*d = (a-b)+(b-z*c)+(z*c-z*d) by ring]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hd)

theorem sum_rough_late {R : ℝ} (hy : 1 ≤ y) (hl : 1 ≤ log y) (hx : 1 ≤ x)
    (hR : 0 ≤ R) (h : ∀ d ∈ T, d ∈ largeParts y ⌊x⌋₊ ∧ d ≠ 1 ∧ log x - log d ≤ R) :
    ∑ d ∈ T, 1/(d:ℝ) ≤ 64*(1+R)/log y := by
  have h₁ := Nat.floor_pos.mpr hx
  refine rough_band hy hl h₁ hR fun d hd => ?_
  obtain ⟨e,k,l⟩ := h d hd
  exact ⟨mem_erase.mpr ⟨k,e⟩, by
    linarith [log_le_log (Nat.cast_pos.mpr h₁) (Nat.floor_le (zero_le_one.trans hx))]⟩

theorem log_floor_iff {d : ℕ} (hd : 0 < d) (hx : 0 < x) :
    d ≤ ⌊x⌋₊ ↔ log d ≤ log x := by
  rw [log_le_log_iff (Nat.cast_pos.mpr hd) hx,Nat.le_floor_iff hx.le]

end
end AffineElliott
end
