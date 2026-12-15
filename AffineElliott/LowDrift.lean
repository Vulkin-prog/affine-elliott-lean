module

public import AffineElliott.Center

/-! # Reinserting the small primes in the centered mean -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {x X y z V t : ℝ} {B f g h w : ℕ → ℂ}

theorem low_transfer (hv : 2 ≤ V) (hx : 0 < x) (hX : 0 < X) (hz : 1 ≤ z) (hz' : log z ≤ V^40)
    (hf : Phase f) (hm : MassBound f V) (hs : ∀ p : ℕ, p.Prime → z < p → f p = 1)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) (hc : Convolves (diffCoeff f) (center X g) w)
    (he : ∀ d : ℕ, 0 < d → log d ≤ V^60/2 →
      ‖tmean t (x/d) (center X g)‖ ≤ 85000/V^24) :
    ‖tmean t x w‖ ≤ 86000/V^19 := by
  have hv₁ : 1 ≤ V := by linarith
  have hv₀ := zero_lt_one.trans_le hv₁
  let S := Ioc 0 ⌊x⌋₊
  let T := S.filter (fun d : ℕ => log d ≤ V^60/2)
  let F := outerTerm (diffCoeff f) (center X g) t x
  have a : ∑ d ∈ T, ‖F d‖ ≤ 85000/V^19 := by
    have h₁ : ∑ d ∈ T, ‖diffCoeff f d‖/d ≤ V :=
      (sum_le_sum_of_subset_of_nonneg (show T ⊆ S from filter_subset _ _)
        (fun d _ _ => by positivity)).trans (hm _)
    calc
      _ ≤ (∑ d ∈ T, ‖diffCoeff f d‖/d) * (85000/V^24) := by
        rw [sum_mul]
        refine sum_le_sum fun d hd => ?_
        obtain ⟨hd,hl⟩ := mem_filter.mp hd
        have hp := (mem_Ioc.mp hd).1
        unfold F
        rw [outer_norm _ _ _ _ hp]
        exact mul_le_mul_of_nonneg_left (he d hp hl) (by positivity)
      _ ≤ V * (85000 / V^24) := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = 85000/V^23 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ hv₁ (by decide))
  have b : ∑ d ∈ S \ T, ‖F d‖ ≤ 32/V^19 := by
    have h₁ : ∀ d ∈ S \ T, d ∈ Ioc 0 ⌊x⌋₊ ∧ V^60/2 ≤ log d := by
      intro d hd
      obtain ⟨hd,ht⟩ := mem_sdiff.mp hd
      exact ⟨hd,le_of_not_gt fun h => ht (mem_filter.mpr ⟨hd,h.le⟩)⟩
    have h₂ := diff_tail hf hm hz hs (by positivity) h₁
    calc
      _ ≤ (∑ d ∈ S \ T, ‖diffCoeff f d‖/d) * 2 := by
        rw [sum_mul]
        refine sum_le_sum fun d hd => ?_
        have hp := (mem_Ioc.mp (h₁ d hd).1).1
        unfold F
        rw [outer_norm _ _ _ _ hp]
        exact mul_le_mul_of_nonneg_left (center_bound t (by positivity) hX hg) (by positivity)
      _ ≤ V * (8 * V^40) / (V^60/2) * 2 := by
        apply le_trans (mul_le_mul_of_nonneg_right h₂ (by norm_num))
        gcongr
      _ = _ := by field_simp; ring
  rw [tmean_convolution t hx hc]
  apply (norm_sum_le _ _).trans
  change (∑ d ∈ S, ‖F d‖) ≤ _
  rw [sum_sdiff_eq_sub (show T ⊆ S from filter_subset _ _)] at b
  apply ((sub_le_iff_le_add.mp b).trans (add_le_add_right a _)).trans
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- A uniform estimate for every eligible frequency. The mean used in the
subtraction depends on X and the input, never on x or the twist. -/
theorem residual_drift_room (hv : 2 ≤ V) (hX : 0 < X) (hL : V^120 ≤ log X) (hz : 1 ≤ z)
    (hz' : log z ≤ V^40) (hy : 1 ≤ y) (hly : V^120 ≤ log y) (hx : 0 < x)
    (he : |log x-log X| ≤ V^60/2) (ht : CofactorRoom t x y (V^60) (V^25))
    (hf : Phase f) (hm : MassBound f V) (hs : ∀ p : ℕ, p.Prime → z < p → f p = 1)
    (hh : Phase h) (hhm : MassBound h V) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) (hc : Convolves (diffCoeff h) (observe y B) g)
    (hw : Convolves (diffCoeff f) (center X g) w) :
    ‖tmean t x w‖ ≤ 86000/V^19 := by
  apply low_transfer hv hx hX hz hz' hf hm hs hg hw
  intro d hd hl
  have hp : (0:ℝ) < d := by positivity
  refine center_drift_room hv hX hL hy hly (by positivity) ?_ ?_ hh hhm hB hg hc
  · rw [log_div hx.ne' hp.ne',abs_le]
    rw [abs_le] at he
    have hd' : 0 ≤ log d := log_nonneg (by exact_mod_cast hd)
    constructor <;> linarith
  · exact ht.shrink hy (by positivity) (div_le_self hx.le (by exact_mod_cast hd))

theorem residual_drift (hv : 2 ≤ V) (hX : 0 < X) (hL : V^120 ≤ log X) (hz : 1 ≤ z)
    (hz' : log z ≤ V^40) (hy : 1 ≤ y) (hly : V^120 ≤ log y) (hx : 0 < x)
    (he : |log x-log X| ≤ V^60/2) (ht : (3+|t| * log x)*log y ≤ exp (V^60))
    (hf : Phase f) (hm : MassBound f V) (hs : ∀ p : ℕ, p.Prime → z < p → f p = 1)
    (hh : Phase h) (hhm : MassBound h V) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) (hc : Convolves (diffCoeff h) (observe y B) g)
    (hw : Convolves (diffCoeff f) (center X g) w) :
    ‖tmean t x w‖ ≤ 86000/V^19 :=
  residual_drift_room hv hX hL hz hz' hy hly hx he (Or.inl ht) hf hm hs hh hhm hB hg hc hw

end
end AffineElliott
end
