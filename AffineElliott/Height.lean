module

public import AffineElliott.Model

/-! # Explicit control of all heights from the moment constraints -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- Inverse moment matrix, with no bound depending on the twists. -/
def decoder {k : ℕ} (v : Fin k → ℝ) := (Matrix.vandermonde v).transpose⁻¹

/-- Uniform real constant for a fixed collection of forms. -/
def amplification {k : ℕ} (v : Fin k → ℝ) :=
  1 + ∑ j, ∑ l, |decoder v j l|

theorem amplification_ge {k : ℕ} (v : Fin k → ℝ) : 1 ≤ amplification v :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

/-- Exact reconstruction, before taking absolute values. -/
theorem recover_heights {k : ℕ} {v : Fin k → ℝ} (hv : Function.Injective v)
    (t : Fin k → ℝ) (j : Fin k) : ∑ l, decoder v j l * moment v t l = t j := by
  let V := (Matrix.vandermonde v).transpose
  have hV : IsUnit V.det := by
    rw [isUnit_iff_ne_zero,show V.det = (Matrix.vandermonde v).det from Matrix.det_transpose _]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hv
  have he : V⁻¹.mulVec (V.mulVec t) = t := by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul V hV,Matrix.one_mulVec]
  exact congrFun he j

/-- Height conclusion of Theorem 1.1, also valid for one form. -/
theorem height_bound {k : ℕ} {v t : Fin k → ℝ} {X K : ℝ} (hv : Function.Injective v)
    (hx : 1 ≤ X) (hK : 0 ≤ K) (hr : Resonance v t X K) (j : Fin k) :
    |t j| ≤ amplification v * K * X^(k-1) := by
  have hx0 : 0 ≤ X := by linarith
  rw [← recover_heights hv t j]
  calc
    _ ≤ ∑ l, |decoder v j l * moment v t l| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, |decoder v j l| * (K*X^(k-1)) := by
      refine sum_le_sum fun l _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hr l).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hx (show l.val ≤ k-1 by omega)) hK)) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul,mul_assoc (amplification v)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact le_trans (single_le_sum (f:=fun i => ∑ l, |decoder v i l|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ j))
        (le_add_of_nonneg_left zero_le_one)

end
end AffineElliott
end
