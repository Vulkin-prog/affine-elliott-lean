module

public import AffineElliott.CosinePrimitive

/-! # A lower estimate for the principal terms over any prime band -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory intervalIntegral
variable {D b t c x : ℝ}

theorem powerPhase_re (t : ℝ) (hx : 0 < x) :
    (powerPhase t x).re = cos (t * log x) := by
  rw [powerPhase,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le,← Complex.exp_ofReal_mul_I_re,Complex.ofReal_mul]
  congr 2
  ring

def cosinePair (c t x : ℝ) := primeDensity 0 x + (c:ℂ) * primeDensity t x

theorem cosinePair_re (c t : ℝ) (hx : 0 < x) :
    (cosinePair c t x).re = (1 + c*cos (t*log x))/log x := by
  rw [cosinePair,Complex.add_re,Complex.re_ofReal_mul,primeDensity,primeDensity,
    Complex.div_ofReal_re,Complex.div_ofReal_re,powerPhase_re 0 hx,powerPhase_re t hx,
    zero_mul,cos_zero,add_div,mul_div_assoc]

theorem cosine_integral (hD : 1 < D) (hb : D ≤ b) (hc : 0 ≤ c) (hc' : c ≤ 1) (t : ℝ) :
    bandPrimitive D c t b - bandPrimitive D c t D ≤
      ((∫ x in D..b, primeDensity 0 x) + (c:ℂ) * ∫ x in D..b, primeDensity t x).re := by
  have h₀ := primeDensity_integrable 0 hD (hD.trans_le hb)
  have h₁ := primeDensity_integrable t hD (hD.trans_le hb)
  have hi : IntervalIntegrable (cosinePair c t) volume D b :=
    h₀.add (h₁.const_mul _)
  have he : (∫ x in D..b, (cosinePair c t x).re) =
      ((∫ x in D..b, primeDensity 0 x) + (c:ℂ) * ∫ x in D..b, primeDensity t x).re := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add h₀ (h₁.const_mul _),
      integral_of_le hb,integral_of_le hb]
    exact integral_re ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp hi)
  rw [← he]
  apply sub_le_integral_of_hasDeriv_right_of_le (g':=bandSlope D c t) hb
  · exact fun x hx => (band_deriv (hD.trans_le hx.1) _ _ _).continuousAt.continuousWithinAt
  · exact fun x hx => (band_deriv (hD.trans hx.1) _ _ _).hasDerivWithinAt
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hb).mp hi).re
  intro x hx
  rw [cosinePair_re _ _ (zero_lt_one.trans (hD.trans hx.1))]
  exact bandSlope_le hD hx.1.le hc hc' t

end
end AffineElliott
end
