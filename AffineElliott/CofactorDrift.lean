module

public import AffineElliott.CofactorWindow

/-! # A joint scale and frequency estimate for any rough-cofactor test -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {x x' y t K U : ℝ} {B : ℕ → ℂ}

/-- Only the logarithm at the inner smooth endpoint matters. The second
alternative uses the upper end of the common rough-divisor window. -/
def CofactorRoom (t x y K U : ℝ) :=
  (3+|t| * log x)*log y ≤ exp K ∨ (3+|t| * (K+2*U*log y))*log y ≤ exp K

theorem CofactorRoom.shrink {v : ℝ} (ht : CofactorRoom t x y K U) (hy : 1 ≤ y)
    (hv : 0 < v) (he : v ≤ x) : CofactorRoom t v y K U := by
  apply Or.imp_left _ ht
  intro h
  have hn := log_nonneg hy
  apply le_trans _ h
  gcongr

/-- Both scale changes and twists can be treated before introducing
the arithmetic convolution. This avoids a separate short-height Halász input. -/
theorem cofactor_drift_room (hy : 1 ≤ y) (hly : 1 ≤ log y) (hK : 1 ≤ K) (hk : K ≤ log y)
    (hU : 2 ≤ U) (hx : 0 < x) (hx' : 0 < x') (hxx : 4*K ≤ log x) (hxx' : 4*K ≤ log x')
    (he : |log x-log x'| ≤ K) (ht : CofactorRoom t x y K U)
    (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1) :
    ‖tmean t x (observe y B) - waveAverage t x * tmean 0 x' (observe y B)‖ ≤
      81000*U*K/log y + 12/U := by
  have ha := window_restrict hy hly hK hk hU hx hx' hxx he hB t
  have hb := window_restrict hy hly hK hk hU hx' hx' hxx' (by simp; linarith) hB 0
  let T := commonWindow x' y K U
  have h₁ : ∀ d ∈ T, 0 < d ∧ ‖tmean t (x/d) (smoothTest y) -
      waveAverage t (x/d) * tmean 0 (x'/d) (smoothTest y)‖ ≤ 400*K/log y := by
    intro d hd
    obtain ⟨hd,h,h'⟩ := mem_filter.mp hd
    have hd' := (mem_large.mp hd).1.1
    have h₀ : (0:ℝ) < d := by positivity
    refine ⟨hd',smooth_drift hy hly hK (by positivity) (by positivity) ?_ ?_ ?_⟩
    · rw [log_div hx'.ne' h₀.ne']; linarith
    · rwa [log_div hx'.ne' h₀.ne',log_div hx.ne' h₀.ne',sub_sub_sub_cancel_right]
    · have hy' : 0 ≤ log y := by linarith
      rcases ht with ht | ht
      · refine le_trans ?_ ht
        gcongr
        exact div_le_self hx.le (by exact_mod_cast hd')
      refine le_trans ?_ ht
      have hs : log (x/d) ≤ K+2*U*log y := by
        rw [log_div hx.ne' h₀.ne']
        linarith [(abs_le.mp he).2]
      gcongr
  have hh := compare_main (g:=B) hx h₁
  have h₂ := window_weight hy hly hU ((log_nonneg_iff hx').mp (by linarith)) hB K
  have h₃ := zero_lt_one.trans_le hly
  have h₄ : 0 ≤ K := by linarith
  have hw := hh.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
  refine (compare_three (wave_average_bound _ hx) ha hw hb).trans ?_
  have hc : 640*K/log y ≤ 1000*U*K/log y := div_le_div_of_nonneg_right (by nlinarith) h₃.le
  convert add_le_add_left hc (80000*U*K/log y + 12/U) using 1 <;> ring

theorem cofactor_drift (hy : 1 ≤ y) (hly : 1 ≤ log y) (hK : 1 ≤ K) (hk : K ≤ log y)
    (hU : 2 ≤ U) (hx : 0 < x) (hx' : 0 < x') (hxx : 4*K ≤ log x) (hxx' : 4*K ≤ log x')
    (he : |log x-log x'| ≤ K) (ht : (3+|t| * log x)*log y ≤ exp K)
    (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1) :
    ‖tmean t x (observe y B) - waveAverage t x * tmean 0 x' (observe y B)‖ ≤
      81000*U*K/log y + 12/U :=
  cofactor_drift_room hy hly hK hk hU hx hx' hxx hxx' he (Or.inl ht) hB

/-- Power-sized parameter form. The small-prime cutoff will have logarithm
at least V^120. V^60 is available for shifts of log x and V^25 for truncation. -/
theorem cofactor_rate_room {V : ℝ} (hv : 2 ≤ V) (hy : 1 ≤ y) (hly : V^120 ≤ log y)
    (hx : 0 < x) (hx' : 0 < x') (hxx : 4*V^60 ≤ log x) (hxx' : 4*V^60 ≤ log x')
    (he : |log x-log x'| ≤ V^60) (ht : CofactorRoom t x y (V^60) (V^25))
    (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1) :
    ‖tmean t x (observe y B) - waveAverage t x * tmean 0 x' (observe y B)‖ ≤
      82000/V^25 := by
  have hv₁ : 1 ≤ V := by linarith
  have hk := one_le_pow₀ hv₁ (n:=60)
  have hk' := (pow_le_pow_right₀ hv₁ (show 60 ≤ 120 by decide)).trans hly
  have hU : 2 ≤ V^25 := hv.trans (le_self_pow₀ hv₁ (by decide))
  have ha := cofactor_drift_room hy (hk.trans hk') hk hk' hU hx hx' hxx hxx' he ht hB
  have hv₀ := zero_lt_one.trans_le hv₁
  have hu : 0 < log y := by linarith
  have hc : 81000*V^25*V^60/log y ≤ 81000/V^25 := by
    rw [div_le_div_iff₀ hu (by positivity)]
    calc
      _ = 81000*V^110 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ hv₁ (by decide : 110 ≤ 120)).trans hly) (by norm_num)
  refine ha.trans ((add_le_add_left hc _).trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem cofactor_rate {V : ℝ} (hv : 2 ≤ V) (hy : 1 ≤ y) (hly : V^120 ≤ log y)
    (hx : 0 < x) (hx' : 0 < x') (hxx : 4*V^60 ≤ log x) (hxx' : 4*V^60 ≤ log x')
    (he : |log x-log x'| ≤ V^60) (ht : (3+|t| * log x)*log y ≤ exp (V^60))
    (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1) :
    ‖tmean t x (observe y B) - waveAverage t x * tmean 0 x' (observe y B)‖ ≤
      82000/V^25 :=
  cofactor_rate_room hv hy hly hx hx' hxx hxx' he (Or.inl ht) hB

end
end AffineElliott
end
