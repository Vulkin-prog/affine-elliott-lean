module

public import AffineElliott.Subtraction
public import AffineElliott.CutoffInverse

/-! # Frequency windows controlled only by the smooth cutoff -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {V L t y : ℝ}

theorem cutoff_room_aux (hl : 6 ≤ L) (hv : 2 ≤ V) (hv' : V^120 = L)
    (ht : |t| ≤ L^10) :
    (3+|t| * (V^60+2*V^25*L))*L ≤ L^14 := by
  have hv₁ : 1 ≤ V := by linarith
  have hl₁ : 1 ≤ L := by linarith
  have hl₀ : 0 ≤ L := by linarith
  have hk := (pow_le_pow_right₀ hv₁ (show 60 ≤ 120 by decide)).trans hv'.le
  have hu := (pow_le_pow_right₀ hv₁ (show 25 ≤ 120 by decide)).trans hv'.le
  calc
    _ ≤ (3+L^10 * (L+2*L*L))*L := by gcongr
    _ = 3*L + L^12 + 2*L^13 := by ring
    _ ≤ 6 * L^13 := by linarith [le_self_pow₀ hl₁ (show 13 ≠ 0 by decide),
      pow_le_pow_right₀ hl₁ (by decide : 12 ≤ 13)]
    _ ≤ _ := by rw [pow_succ L 13,mul_comm];gcongr

theorem cutoff_room : ∀ᶠ y : ℝ in atTop, ∀ x t : ℝ, |t| ≤ (log y)^10 →
    CofactorRoom t x y ((driftScale y 1)^60) ((driftScale y 1)^25) := by
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 6,
    loglog_power 1 (show (0:ℝ) < 1/2 by norm_num) 14 (by norm_num),
    (log_power_grows (show (0:ℝ) < 1/120 by norm_num)).eventually_ge_atTop 2]
    with y hy hh hv x t ht
  have hy' : 0 < log y := by linarith
  obtain ⟨h₁,_,h₂⟩ := scale_pow hy' 1
  rw [rpow_one] at h₁
  right
  refine (cutoff_room_aux hy hv h₁ ht).trans ?_
  rw [h₂,← log_le_iff_le_exp (by positivity),log_pow]
  simpa using hh

theorem cutoff_height (U : ℝ) :
    ∀ᶠ y : ℝ in atTop, (6*U^2*log y)^8 ≤ (log y)^10 := by
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop ((6*U^2)^8),
    tendsto_log_atTop.eventually_ge_atTop 1] with y h h'
  rw [mul_pow,show (10:ℕ) = 2+8 by decide,pow_add]
  exact mul_le_mul_of_nonneg_right (h.trans (le_self_pow₀ h' (by decide))) (by positivity)

def slowSplit (y : ℝ) := splitScale y 1
def slowScale (y : ℝ) := driftScale y 1

theorem slowSplit_grows : Tendsto slowSplit atTop atTop :=
  tendsto_exp_atTop.comp (log_power_grows (show (0:ℝ)<1/3 by norm_num))

theorem slowScale_grows : Tendsto slowScale atTop atTop :=
  log_power_grows (show (0:ℝ) < 1/120 by norm_num)

theorem slow_range : ∀ᶠ y : ℝ in atTop, ∀ s : PhaseSite, s.cutoff = y →
    DriftRange s y (slowSplit y) (1/1000) (slowScale y) := by
  filter_upwards [drift_scales (α:=1) (κ:=1/1000) one_pos (by norm_num) (by norm_num),
    eventually_gt_atTop 0] with y h hy s hs
  exact h s (by simp [PhaseSite.admissible,hs,exp_log hy])

theorem cutoff_shift (r : ℝ) (hr : 0 < r) :
    ∀ᶠ y : ℝ in atTop, ∀ X : ℝ, 0 < X →
      |log (r*X)-log X| ≤ (slowScale y)^60/4 := by
  filter_upwards [((tendsto_pow_atTop (by decide : 60 ≠ 0)).comp slowScale_grows).eventually_ge_atTop
    (4*|log r|)] with y h X hX
  change 4*|log r| ≤ (slowScale y)^60 at h
  rw [log_mul hr.ne' hX.ne',add_sub_cancel_right]
  linarith

end
end AffineElliott
end
