module

public import AffineElliott.DriftScales
public import AffineElliott.ClassDilation
public import AffineElliott.CofactorDrift

/-! # Stability of a rough-cofactor mean under a fixed scale change -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {X y : ℕ → ℝ} {B : ℕ → ℕ → ℂ} {r : ℝ}

theorem slow_mean_rate (hr : 0 < r) :
    ∀ᶠ y : ℝ in atTop, ∀ x : ℝ, y ≤ x → ∀ B : ℕ → ℂ,
    (∀ n, 0 < n → ‖B n‖ ≤ 1) →
    ‖tmean 0 (r*x) (observe y B) - tmean 0 x (observe y B)‖ ≤
      82000 / (driftScale y 1)^25 := by
  have ht : Tendsto (fun y => driftScale y 1) atTop atTop := log_power_grows (by norm_num)
  filter_upwards [ht.eventually_ge_atTop 2,((tendsto_pow_atTop (by decide : 60 ≠ 0)).comp ht).eventually_ge_atTop (5+|log r|),
    eventually_gt_atTop 1,frequency_room (A:=1) le_rfl (α:=1) one_pos] with y hv hk hy hf
  intro x hx B hB
  have h₀ := zero_lt_one.trans hy
  have hx₀ := h₀.trans_le hx
  have he := (scale_pow (log_pos hy) 1).1
  rw [rpow_one] at he
  have hm : (driftScale y 1)^60 * (driftScale y 1)^60 ≤ log x := by
    rw [← pow_add]
    exact he.le.trans (log_le_log h₀ hx)
  have hh := (hf y (by rw [sub_self,abs_zero]; positivity)).2 y hy.le le_rfl 0
    (by rw [abs_zero]; positivity)
  simp only [abs_zero,zero_mul,add_zero] at hh
  change 5 + |log r| ≤ driftScale y 1 ^ 60 at hk
  have hk' : |log r| ≤ (driftScale y 1)^60 := by linarith
  have hl : 5*(driftScale y 1)^60 ≤ log x :=
    (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (log r)]) (by positivity)).trans hm
  have hg := cofactor_rate hv hy.le he.le (mul_pos hr hx₀) hx₀
    (by rw [log_mul hr.ne' hx₀.ne']; linarith [(abs_le.mp hk').1])
    (by linarith [abs_nonneg (log r)])
    (by rwa [log_mul hr.ne' hx₀.ne',add_sub_cancel_right])
    (t:=0) (by simpa using hh) hB
  rwa [wave_zero (mul_pos hr hx₀),one_mul] at hg

theorem slow_mean (hX : Tendsto X atTop atTop) (hy : Tendsto y atTop atTop)
    (hy' : ∀ᶠ i in atTop, y i ≤ X i) (hB : ∀ i n, 0 < n → ‖B i n‖ ≤ 1)
    (hr : 0 < r) :
    negligible X (fun i => (∑ n ∈ Ioc 0 ⌊r * X i⌋₊, observe (y i) (B i) n) -
      ((r * X i:ℝ):ℂ) * tmean 0 (X i) (observe (y i) (B i))) := by
  intro ε hε
  have ht : Tendsto (fun y => driftScale y 1) atTop atTop := log_power_grows (by norm_num)
  have hk := (tendsto_pow_atTop (by decide : 25 ≠ 0)).comp (ht.comp hy)
  filter_upwards [hy.eventually (slow_mean_rate hr),hy',hX.eventually_gt_atTop 0,
    hk.eventually_ge_atTop (82000*r/ε),hy.eventually_gt_atTop 1] with i hh hi hx hl hu
  change 82000*r/ε ≤ (driftScale (y i) 1)^25 at hl
  have hc : 0 < (driftScale (y i) 1)^25 := pow_pos (rpow_pos_of_pos (log_pos hu) _) _
  have he := hh _ hi _ (hB i)
  have h : 0 < r * X i := mul_pos hr hx
  rw [tmean_zero (r*X i), div_sub' (by exact_mod_cast h.ne' : ((r * X i:ℝ):ℂ) ≠ 0),
    norm_div,Complex.norm_real,Real.norm_of_nonneg h.le,div_le_iff₀ h] at he
  refine he.trans ?_
  rw [← mul_assoc,div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mpr
    (by linarith [(div_le_iff₀ hε).mp hl])) hx.le

end
end AffineElliott
end
