module

public import AffineElliott.MeanCompare

/-! # Uniform power twists of the smooth counting function -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {K x x' y t L : ℝ}

def smoothDensity (y L : ℝ) :=
  ∑ d ∈ largeParts y ⌊exp L⌋₊, muC d / (d:ℂ)

theorem smooth_inner (hl' : 0 ≤ L) (hx : 0 < x) (hL : L ≤ log x) (t y : ℝ) :
    ‖(∑ d ∈ largeParts y ⌊exp L⌋₊, outerTerm muC (fun _ => 1) t x d) -
      waveAverage t x * smoothDensity y L‖ ≤
    exp L * ((3+|t| * log x)/x) := by
  have h₀ : exp L ≤ x := (le_log_iff_exp_le hx).mp hL
  have hl : 0 ≤ log x := hl'.trans hL
  rw [smoothDensity,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ((3+|t| * log x)/x) ?_).trans ?_)
  · intro d hd
    obtain ⟨⟨h,l⟩,_⟩ := mem_large.mp hd
    have hd₀ : (0:ℝ) < d := by positivity
    have hx' : 1 ≤ x / d := (one_le_div hd₀).mpr
      (((Nat.le_floor_iff (exp_pos L).le).mp l).trans h₀)
    have e : outerTerm muC (fun _ => 1) t x d - waveAverage t x * (muC d / d) =
        (muC d / d * arch t d) * (tmean t (x/d) (fun _ => 1) - waveAverage t (x/d)) := by
      rw [outerTerm,mul_sub,mul_assoc _ (arch t d) (waveAverage _ _),wave_scale _ h hx]
      ring
    rw [e,norm_mul,norm_mul,norm_div,Complex.norm_natCast,(arch_phase _).2 d h,mul_one]
    calc
      _ ≤ 1/(d:ℝ) * ((3 + |t| * log x)/(x/d)) := by
        refine mul_le_mul (div_le_div_of_nonneg_right (mu_norm _) hd₀.le)
          ((tmean_one t hx').trans ?_) (norm_nonneg _) (by positivity)
        gcongr
        exact div_le_self hx.le (by exact_mod_cast h)
      _ = _ := by field_simp
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine le_trans ?_ (Nat.floor_le (exp_pos L).le)
    exact_mod_cast (card_le_card (show largeParts y ⌊exp L⌋₊ ⊆ Ioc 0 ⌊exp L⌋₊ from
      filter_subset _ _)).trans (by simp)

theorem smooth_approx (hy : 1 ≤ y) (hly : 1 ≤ log y) (hk : 1 ≤ K)
    (hx : 0 < x) (hl : 0 ≤ L) (h₁ : L + K ≤ log x) (h₂ : log x ≤ L+2*K)
    (ht : (3+|t| * log x)*log y ≤ exp K) :
    ‖tmean t x (smoothTest y) - waveAverage t x * smoothDensity y L‖ ≤
      200*K/log y := by
  let S := largeParts y ⌊x⌋₊
  let T := largeParts y ⌊exp L⌋₊
  let a := outerTerm muC (fun _ => 1) t x
  have h₀ : 1 ≤ x := (log_nonneg_iff hx).mp (by linarith)
  have hl₁ : L ≤ log x := by linarith
  have h₃ := (le_log_iff_exp_le hx).mp hl₁
  have hsub : T ⊆ S := filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.floor_mono h₃))
  have hb : ∑ d ∈ S \ T, 1/(d:ℝ) ≤ 64*(1+2*K)/log y := by
    refine sum_rough_late hy hly h₀ (by linarith) fun d hd => ?_
    obtain ⟨h,h'⟩ := mem_sdiff.mp hd
    obtain ⟨⟨g,_⟩,l⟩ := mem_large.mp h
    have hv : exp L < d := lt_of_not_ge fun u => h' (mem_large.mpr ⟨⟨g,Nat.le_floor u⟩,l⟩)
    have hw := log_lt_log (exp_pos _) hv
    rw [log_exp] at hw
    refine ⟨h,?_,by linarith⟩
    rintro rfl
    simp at hw
    linarith
  have hv : ‖tmean t x (smoothTest y) - ∑ d ∈ T, a d‖ ≤ 64*(1+2*K)/log y := by
    rw [smooth_mean _ _ hx]
    refine (sum_restrict (f:=a) hsub).trans (le_trans (sum_le_sum fun d hd => ?_) hb)
    exact (outer_bound t hx (mem_large.mp (mem_sdiff.mp hd).1).1.1
      (h:=fun _ => 1) (fun _ _ => by simp)).trans
        (div_le_div_of_nonneg_right (mu_norm _) (by positivity))
  have hc : exp L * ((3+|t| * log x)/x) ≤ 1/log y := by
    have he := (exp_le_exp.mpr h₁)
    rw [exp_add,exp_log hx] at he
    rw [← mul_div_assoc,div_le_div_iff₀ hx (by linarith : 0 < log y),one_mul,mul_assoc]
    exact (mul_le_mul_of_nonneg_left ht (exp_pos L).le).trans he
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ d ∈ T, a d) _).trans
  refine (add_le_add hv ((smooth_inner hl hx hl₁ t y).trans hc)).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem smooth_drift (hy : 1 ≤ y) (hly : 1 ≤ log y) (hk : 1 ≤ K)
    (hx : 0 < x) (hx' : 0 < x') (h₁ : 2*K ≤ log x') (h₂ : |log x-log x'| ≤ K)
    (ht : (3+|t| * log x)*log y ≤ exp K) :
    ‖tmean t x (smoothTest y) - waveAverage t x * tmean 0 x' (smoothTest y)‖ ≤
      400*K/log y := by
  let L := min (log x) (log x') - K
  rw [abs_le] at h₂
  have hl : 0 ≤ L := sub_nonneg.mpr (le_min (by linarith) (by linarith))
  have h : L + K ≤ log x ∧ L + K ≤ log x' ∧ log x ≤ L+2*K ∧ log x' ≤ L+2*K := by
    unfold L
    rcases le_total (log x) (log x') with e|e
    · rw [min_eq_left e]; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]
    rw [min_eq_right e]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have a := smooth_approx hy hly hk hx hl h.1 h.2.2.1 ht
  have h₃ : (3+|(0:ℝ)| * log x')*log y ≤ exp K := by
    rw [abs_zero,zero_mul,add_zero]
    exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg (abs_nonneg t) (show 0 ≤ log x by linarith))) (show 0 ≤ log y by linarith)) ht
  have b := smooth_approx hy hly hk hx' hl h.2.1 h.2.2.2 h₃
  rw [wave_zero hx',one_mul] at b
  exact (compare_three (wave_average_bound t hx) a (show ‖waveAverage t x * smoothDensity y L - waveAverage t x * smoothDensity y L‖ ≤ 0 by simp)
    b).trans_eq (by ring)

end
end AffineElliott
end
