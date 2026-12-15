module

public import AffineElliott.LogDerivatives
public import AffineElliott.Interpolation

/-! # Upper estimates and an interpolation test for a small derivative -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k : ℕ} {v t : Fin k → ℝ} {x X R : ℝ}

def slopeCost (v : Fin k → ℝ) (d : ℕ) :=
  |logMultiplier d| * (kernelCost k d + taylorCost v d)

theorem slopeCost_nonneg (v : Fin k → ℝ) (d : ℕ) : 0 ≤ slopeCost v d :=
  mul_nonneg (abs_nonneg _) (add_nonneg (sum_nonneg fun _ _ => kernelCoeff_nonneg _ _)
    (taylorCost_nonneg _ _))

theorem scaledKernel_upper (hv : Function.Injective v) (hX : 2*shiftRadius v ≤ X)
    (hx : X ≤ x) (t : Fin k → ℝ) (d : ℕ) :
    |scaledKernel v t d x| ≤ (kernelCost k d + taylorCost v d) * momentSize v t X := by
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge v]
  have hp := zero_lt_one.trans_le h₀
  have h := scaled_taylor hv hX hx t d
  have he := h.trans (div_le_self (mul_nonneg (taylorCost_nonneg _ _) (momentSize_nonneg _ _ hp.le)) h₀)
  rw [add_comm,add_mul]
  have hg := (abs_sub_abs_le_abs_sub _ _).trans he
  linarith only [hg,polynomial_bound v t hp hx d]

theorem slope_upper (hv : Function.Injective v) (hX : 2*shiftRadius v ≤ X)
    (hx : X ≤ x) (t : Fin k → ℝ) (d : ℕ) :
    |logSlope v t d x| ≤ slopeCost v d * momentSize v t X / X^(d+1) := by
  have hp : 0 < X := by linarith [shiftRadius_ge v]
  have hp' := hp.trans_le hx
  rw [le_div_iff₀ (by positivity),mul_comm]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hx _) (abs_nonneg _)).trans
  rw [← abs_of_pos (pow_pos hp' (d+1)),← abs_mul,scaled_identity _ _ _ hp',abs_mul,
    slopeCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left (scaledKernel_upper hv hX hx _ _) (abs_nonneg _)

theorem slope_small (hv : Function.Injective v) (hX : 2*shiftRadius v ≤ X)
    (hx : X ≤ x) (hu : x ≤ 3*X) (hr : 0 < R) (hr' : R ≤ X) (d : ℕ)
    (h : |logSlope v t d x| ≤ momentSize v t X / (X^(d+1)*R)) :
    |∑ l, (X/x)^l.val * logCoeff v t X d l| ≤
      (3^(d+1)+taylorCost v d) * (momentSize v t X / R) := by
  have hp := hr.trans_le hr'
  have hp' := hp.trans_le hx
  have hb := momentSize_nonneg v t hp.le
  have hl : |scaledKernel v t d x| ≤ 3^(d+1)*(momentSize v t X/R) := by
    apply (le_mul_of_one_le_left (abs_nonneg _) (logMultiplier_ge d)).trans
    rw [← abs_mul,← scaled_identity _ _ _ hp',abs_mul,abs_of_pos (pow_pos hp' _)]
    refine (mul_le_mul (pow_le_pow_left₀ hp'.le hu _) h (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_pow]
    field_simp
  have he := scaled_taylor hv hX hx t d
  have he' := he.trans (div_le_div_of_nonneg_left (mul_nonneg (taylorCost_nonneg _ _) hb) hr hr')
  rw [abs_sub_comm] at he'
  have hg := abs_sub_abs_le_abs_sub _ _ |>.trans he'
  rw [add_mul,← mul_div_assoc,← mul_div_assoc]
  rw [← mul_div_assoc] at hl
  linarith only [hg,hl]

end
end AffineElliott
end
