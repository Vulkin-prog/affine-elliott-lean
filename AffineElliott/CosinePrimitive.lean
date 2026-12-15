module

public import AffineElliott.PrimeIntegral
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # A bounded primitive inequality for the uniform cosine lower bound -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory intervalIntegral

variable {u x a b t D c : ℝ}

/-- This bounded antiderivative minorant also works at zero frequency. -/
def cosMinor (u : ℝ) := (3 + sin u)/(1+u)
def cosSlope (u : ℝ) := (cos u * (1+u) - (3+sin u))/(1+u)^2

theorem cosMinor_range (hu : 0 ≤ u) : 0 ≤ cosMinor u ∧ cosMinor u ≤ 4 := by
  unfold cosMinor
  exact ⟨div_nonneg (by linarith [neg_one_le_sin u]) (by positivity),
    (div_le_iff₀ (by positivity)).mpr (by linarith [sin_le_one u])⟩

theorem cosMinor_deriv (hu : 0 ≤ u) : HasDerivAt cosMinor (cosSlope u) u := by
  have h := (((hasDerivAt_sin u).const_add 3).div ((hasDerivAt_id' u).const_add 1) (by dsimp; positivity))
  simp only [mul_one] at h
  exact h

theorem cosSlope_bound (hu : 0 ≤ u) : u * cosSlope u ≤ cos u := by
  rw [cosSlope,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hh : -(1+u) * cos u ≤ u * (3+sin u) := by
    rcases le_total u 1 with h|h
    · have h' : 0 ≤ cos u := cos_nonneg_of_mem_Icc ⟨by linarith [pi_gt_three],by linarith [pi_gt_three]⟩
      exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) h').trans
        (mul_nonneg hu (by linarith [neg_one_le_sin u]))
    nlinarith [neg_one_le_cos u,neg_one_le_sin u]
  linarith only [hh]

def bandPrimitive (D c t x : ℝ) :=
  D * (log (log x) + c * cosMinor (|t| * log x))

def bandSlope (D c t x : ℝ) :=
  D / (x * log x) * (1 + c * (|t| * log x * cosSlope (|t| * log x)))

theorem band_deriv (hx : 1 < x) (D c t : ℝ) :
    HasDerivAt (bandPrimitive D c t) (bandSlope D c t x) x := by
  have hp := zero_lt_one.trans hx
  have hl := log_pos hx
  have h := hasDerivAt_log hp.ne'
  have h₁ := h.const_mul |t|
  have h₂ := (cosMinor_deriv (mul_nonneg (abs_nonneg t) hl.le)).comp x h₁
  convert ((h.log hl.ne').add (h₂.const_mul c)).const_mul D using 1
  all_goals first | rfl | (unfold bandSlope; field_simp)

theorem bandSlope_le (hD : 1 < D) (hd : D ≤ x) (hc : 0 ≤ c) (hc' : c ≤ 1) (t : ℝ) :
    bandSlope D c t x ≤ (1+c*cos (t * log x))/log x := by
  have hl := log_pos (hD.trans_le hd)
  have hp := zero_lt_one.trans (hD.trans_le hd)
  have he : cos (|t| * log x) = cos (t * log x) := by
    rw [← abs_of_pos hl,← abs_mul,cos_abs,abs_of_pos hl]
  have h := cosSlope_bound (mul_nonneg (abs_nonneg t) hl.le)
  rw [he] at h
  have hs : 0 ≤ 1+c*cos (t*log x) := by nlinarith [neg_one_le_cos (t*log x)]
  unfold bandSlope
  calc
    _ ≤ D / (x*log x) * (1 + c*cos (t*log x)) := by
      have : 0 < D := by linarith
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hc))
        (by positivity)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hl]
      linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hs) hl.le]

end
end AffineElliott
end
