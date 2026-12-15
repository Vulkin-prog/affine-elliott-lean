module

public import AffineElliott.RealWave

/-! # A two-index Taylor estimate for inverse powers -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {d k : ℕ} {u : ℝ}

/-- Coefficients of the inverse power in the variable -u. -/
def kernelCoeff : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _+1 => 0
  | d+1, l+1 => kernelCoeff d (l+1) + kernelCoeff (d+1) l

theorem kernelCoeff_nonneg (d l : ℕ) : 0 ≤ kernelCoeff d l := by
  induction d generalizing l with
  | zero => cases l <;> simp [kernelCoeff]
  | succ d ih =>
    induction l with
    | zero => simp [kernelCoeff]
    | succ l h => rw [kernelCoeff]; exact add_nonneg (ih _) h

theorem kernelCoeff_ge (d l : ℕ) : 1 ≤ kernelCoeff (d+1) l := by
  induction l with
  | zero => simp [kernelCoeff]
  | succ l ih =>
    rw [kernelCoeff]
    exact ih.trans (le_add_of_nonneg_left (kernelCoeff_nonneg _ _))

def kernelTrunc (d k : ℕ) (u : ℝ) := ∑ l ∈ range k, kernelCoeff d l * (-u)^l

def invKernel (d : ℕ) (u : ℝ) := (1+u)⁻¹ ^ d

theorem invKernel_step (d : ℕ) (hu : |u| ≤ 1/2) :
    invKernel (d+1) u = invKernel d u + (-u)*invKernel (d+1) u := by
  have h : 1+u ≠ 0 := by linarith [(abs_le.mp hu).1]
  unfold invKernel
  rw [pow_succ]
  field_simp
  ring

theorem kernelTrunc_step (d k : ℕ) (u : ℝ) :
    kernelTrunc (d+1) (k+1) u = kernelTrunc d (k+1) u + (-u)*kernelTrunc (d+1) k u := by
  rw [kernelTrunc,kernelTrunc,kernelTrunc,sum_range_succ',sum_range_succ' (n:=k)
    (f:=fun l => kernelCoeff d l * (-u)^l)]
  simp only [kernelCoeff,add_mul,sum_add_distrib]
  rw [add_right_comm,mul_sum]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [pow_succ]
  ring

theorem invKernel_norm (d : ℕ) (hu : |u| ≤ 1/2) : |invKernel d u| ≤ 2^d := by
  rw [invKernel,abs_pow,abs_inv]
  have h : 1/2 ≤ |1+u| := by linarith [(abs_le.mp hu).1,le_abs_self (1+u)]
  exact pow_le_pow_left₀ (by positivity)
    (by rw [← one_div,div_le_iff₀ (by linarith : 0 < |1+u|)]; linarith) _

theorem inverse_power_taylor (d k : ℕ) (hu : |u| ≤ 1/2) :
    |invKernel d u - kernelTrunc d k u| ≤ 2^(d+k) * |u|^k := by
  induction d generalizing k with
  | zero =>
    cases k with
    | zero => simp [invKernel,kernelTrunc]
    | succ k =>
      rw [kernelTrunc,sum_range_succ']
      simp only [kernelCoeff,zero_mul,sum_const_zero,pow_zero,one_mul,zero_add,invKernel,
        sub_self,abs_zero]
      positivity
  | succ d ih =>
    induction k with
    | zero => simpa [kernelTrunc] using invKernel_norm (d+1) hu
    | succ k h =>
      rw [invKernel_step d hu,kernelTrunc_step,add_sub_add_comm,← mul_sub]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_neg]
      apply (add_le_add (ih (k+1)) (mul_le_mul_of_nonneg_left h (abs_nonneg _))).trans_eq
      rw [show d+(k+1)=d+1+k by omega,show d+1+(k+1)=(d+1+k)+1 by omega,
        pow_succ (2:ℝ),pow_succ |u|]
      ring

theorem kernelTaylor_fin (d k : ℕ) (hu : |u| ≤ 1/2) :
    |invKernel d u - ∑ l : Fin k, kernelCoeff d l.val * (-u)^l.val| ≤ 2^(d+k) * |u|^k := by
  simpa only [kernelTrunc,← Fin.sum_univ_eq_sum_range] using inverse_power_taylor d k hu

end
end AffineElliott
end
