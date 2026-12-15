module

public import AffineElliott.MomentSize
public import AffineElliott.KernelTaylor

/-! # Uniform expansion in the scaled frequency moments -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k : ℕ} {v t : Fin k → ℝ} {x X : ℝ}

/-- Polynomial coefficients in X/x, prior to the signed factorial. -/
def logCoeff (v t : Fin k → ℝ) (X : ℝ) (d : ℕ) (l : Fin k) :=
  (-1:ℝ)^l.val * kernelCoeff (d+1) l.val * (moment v t l / X^l.val)

def scaledKernel (v t : Fin k → ℝ) (d : ℕ) (x : ℝ) :=
  ∑ i, t i * invKernel (d+1) (v i/x)

def taylorCost (v : Fin k → ℝ) (d : ℕ) :=
  k*amplification v * 2^(d+1+k) * (shiftRadius v)^k

theorem taylorCost_nonneg (v : Fin k → ℝ) (d : ℕ) : 0 ≤ taylorCost v d := by
  have h := zero_le_one.trans (amplification_ge v)
  have u := zero_le_one.trans (shiftRadius_ge v)
  unfold taylorCost
  positivity

theorem logCoeff_abs (v t : Fin k → ℝ) (hx : 0 < X) (d : ℕ) (l : Fin k) :
    |logCoeff v t X d l| = kernelCoeff (d+1) l.val * (|moment v t l|/X^l.val) := by
  rw [logCoeff,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (kernelCoeff_nonneg _ _),abs_div,abs_pow,abs_of_pos hx]

theorem logCoeff_ge (v t : Fin k → ℝ) (hx : 0 < X) (d : ℕ) (l : Fin k) :
    |moment v t l|/X^l.val ≤ |logCoeff v t X d l| := by
  rw [logCoeff_abs v t hx]
  exact le_mul_of_one_le_left (by positivity) (kernelCoeff_ge d _)

theorem polynomial_collect (v t : Fin k → ℝ) (hx : 0 < X) (x : ℝ) (d : ℕ) :
    (∑ i, t i * ∑ l : Fin k, kernelCoeff (d+1) l.val * (-(v i/x))^l.val) =
      ∑ l, (X/x)^l.val * logCoeff v t X d l := by
  simp only [mul_sum,logCoeff,moment,sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
  rw [div_pow,← neg_div,div_pow,neg_eq_neg_one_mul (v i),mul_pow]
  have h : X^l.val ≠ 0 := by positivity
  field_simp

theorem scaled_taylor (hv : Function.Injective v) (hX : 2*shiftRadius v ≤ X)
    (hx : X ≤ x) (t : Fin k → ℝ) (d : ℕ) :
    |scaledKernel v t d x - ∑ l, (X/x)^l.val * logCoeff v t X d l| ≤
      taylorCost v d * momentSize v t X / X := by
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge v]
  have hp := zero_lt_one.trans_le h₀
  have hR := zero_lt_one.trans_le (shiftRadius_ge v)
  have hB := momentSize_nonneg v t hp.le
  have hA := zero_lt_one.trans_le (amplification_ge v)
  rw [scaledKernel,← polynomial_collect _ _ hp,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_card_nsmul _ _ (amplification v * momentSize v t X * 2^(d+1+k) *
    shiftRadius v ^ k / X) ?_).trans_eq ?_
  · intro i _
    have hk : 0 < k := Fin.pos i
    rw [← mul_sub,abs_mul]
    apply (mul_le_mul (sized_heights hv h₀ t i) (kernelTaylor_fin (d+1) k
      (shiftRadius_half hX hx i)) (abs_nonneg _) (by positivity)).trans
    have he : |v i/x| ≤ shiftRadius v / X := by
      rw [abs_div,abs_of_pos (hp.trans_le hx)]
      exact div_le_div₀ hR.le (shiftRadius_bound v i) hp hx
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) he k) (by positivity)) (by positivity)).trans_eq ?_
    rw [div_pow,show X^k = X^(k-1)*X by rw [← pow_succ,Nat.sub_add_cancel hk]]
    field_simp
  · rw [nsmul_eq_mul,card_univ,Fintype.card_fin,taylorCost]
    ring

def kernelCost (k d : ℕ) := ∑ l : Fin k, kernelCoeff (d+1) l.val

theorem polynomial_bound (v t : Fin k → ℝ) (hX : 0 < X) (hx : X ≤ x) (d : ℕ) :
    |∑ l, (X/x)^l.val * logCoeff v t X d l| ≤ kernelCost k d * momentSize v t X := by
  rw [kernelCost,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun l _ => ?_
  rw [abs_mul,abs_pow,logCoeff_abs v t hX]
  have he : |X/x| ≤ 1 := by rw [abs_of_pos (div_pos hX (hX.trans_le hx)),div_le_one (hX.trans_le hx)]; exact hx
  apply (mul_le_of_le_one_left (mul_nonneg (kernelCoeff_nonneg _ _) (by positivity))
    (pow_le_one₀ (abs_nonneg _) he)).trans
  exact mul_le_mul_of_nonneg_left (momentSize_bound _ _ hX _) (kernelCoeff_nonneg _ _)

end
end AffineElliott
end
