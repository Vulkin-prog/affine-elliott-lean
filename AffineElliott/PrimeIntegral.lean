module

public import AffineElliott.Cutoff
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The continuous main term and a unit-cell error for logarithmic weights -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory
open intervalIntegral

/-- The archimedean factor of the twist, now on real arguments. -/
def powerPhase (t v : ℝ) : ℂ := (v:ℂ)^((t:ℂ)*Complex.I)

/-- The integrand in the principal term of Lemma 3.1. -/
def primeDensity (t v : ℝ) : ℂ := powerPhase t v / (log v:ℂ)

theorem powerPhase_norm (t : ℝ) {v : ℝ} (hv : 0 < v) : ‖powerPhase t v‖ = 1 := by
  rw [powerPhase, Complex.norm_cpow_eq_rpow_re_of_pos hv]
  simp

theorem powerPhase_integrable (t : ℝ) (a b : ℝ) :
    IntervalIntegrable (powerPhase t) volume a b :=
  intervalIntegrable_cpow' (by simp)

theorem powerPhase_integral (t a b : ℝ) :
    (∫ v in a..b, powerPhase t v) =
      ((b:ℂ)^((t:ℂ)*Complex.I+1) - (a:ℂ)^((t:ℂ)*Complex.I+1)) /
        ((t:ℂ)*Complex.I+1) :=
  integral_cpow (Or.inl (by simp))

theorem powerPhase_integral_norm (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ v in a..b, powerPhase t v‖ ≤ b-a := by
  have h : ∀ v ∈ Set.uIoc a b, ‖powerPhase t v‖ ≤ 1 := by
    rw [Set.uIoc_of_le hab]
    exact fun v hv => (powerPhase_norm t (ha.trans hv.1)).le
  simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using norm_integral_le_of_norm_le_const h

theorem primeDensity_integrable (t : ℝ) {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (primeDensity t) volume a b := by
  have h : ∀ v ∈ Set.uIcc a b, 1 < v := fun _ hv => (lt_min ha hb).trans_le hv.1
  have hc : ContinuousOn (fun v => ((log v:ℝ):ℂ)⁻¹) (Set.uIcc a b) := by
    refine ContinuousOn.inv₀ ?_ (fun v hv => Complex.ofReal_ne_zero.mpr (log_pos (h v hv)).ne')
    exact Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_log.mono (fun v hv => (zero_lt_one.trans (h v hv)).ne'))
  unfold primeDensity
  simpa only [div_eq_mul_inv, Complex.ofReal_inv] using
    (powerPhase_integrable t a b).mul_continuousOn hc

theorem primeDensity_norm (t : ℝ) {v : ℝ} (hv : 1 < v) :
    ‖primeDensity t v‖ = (log v)⁻¹ := by
  rw [primeDensity,norm_div,powerPhase_norm t (by linarith),Complex.norm_real,
    Real.norm_of_nonneg (log_pos hv).le,one_div]

theorem log_inv_anti {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (log b)⁻¹ ≤ (log a)⁻¹ :=
  by simpa only [one_div] using one_div_le_one_div_of_le (log_pos ha) (log_le_log (by linarith) hab)

theorem primeDensity_short (t : ℝ) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (h : b ≤ a+1) : ‖∫ v in a..b, primeDensity t v‖ ≤ (log 2)⁻¹ := by
  have hc : ∀ v ∈ Set.uIoc a b, ‖primeDensity t v‖ ≤ (log 2)⁻¹ := by
    rw [Set.uIoc_of_le hab]
    intro v hv
    rw [primeDensity_norm t (by linarith [hv.1])]
    exact log_inv_anti (by norm_num) (ha.trans hv.1.le)
  refine (norm_integral_le_of_norm_le_const hc).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (log_pos (by norm_num : (1:ℝ)<2)).le)
    (by linarith)

/-- The error from freezing the inverse logarithm at the right endpoint
is bounded by the drop of that weight across the unit interval. -/
theorem primeDensity_cell (t : ℝ) {x : ℝ} (hx : 1 < x) :
    ‖((log (x+1))⁻¹:ℝ) * (∫ v in x..x+1, powerPhase t v) -
      ∫ v in x..x+1, primeDensity t v‖ ≤ (log x)⁻¹ - (log (x+1))⁻¹ := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    ((powerPhase_integrable t x (x+1)).const_mul _)
    (primeDensity_integrable t hx (by linarith))]
  have hc : ∀ v ∈ Set.uIoc x (x+1),
      ‖(((log (x+1))⁻¹:ℝ):ℂ) * powerPhase t v - primeDensity t v‖ ≤
        (log x)⁻¹ - (log (x+1))⁻¹ := by
    rw [Set.uIoc_of_le (by linarith)]
    intro v hv
    have h := hx.trans hv.1
    rw [primeDensity,div_eq_mul_inv,mul_comm (powerPhase t v),← Complex.ofReal_inv,
      ← sub_mul,← Complex.ofReal_sub,norm_mul,powerPhase_norm t (by linarith),mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (log_inv_anti h hv.2)),
      neg_sub]
    exact sub_le_sub (log_inv_anti hx hv.1.le) le_rfl
  simpa using norm_integral_le_of_norm_le_const hc

end
end AffineElliott
end
