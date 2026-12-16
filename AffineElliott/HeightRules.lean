module

public import Chowla.Terminal.Center

/-! # Polynomial bounds for rational calculations in fixed dimensions -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open OAI.Erdos3
variable {p : ℝ} {a b c d h k n r : ℕ}

/-- H ≤ (exp p)^a. The exponent includes dimension factors only. -/
def Height (p : ℝ) (a h : ℕ) : Prop := (h:ℝ) ≤ exp (a*p)

theorem Height.ceil (hp : 1 ≤ p) : Height p 2 ⌈exp p⌉₊ := by
  apply le_trans (ceil_exp_le_exp_add_one (zero_le_one.trans hp))
  apply exp_le_exp.mpr
  push_cast
  linarith

theorem Height.bound (hp : 1 ≤ p) (hh : h ≤ a) : Height p a h := by
  refine le_trans (b := (a:ℝ)) (by exact_mod_cast hh) ?_
  refine le_trans ?_ (add_one_le_exp _)
  linarith [le_mul_of_one_le_right (Nat.cast_nonneg a) hp]

theorem Height.mono (hf : Height p a h) (hp : 0 ≤ p) (ha : a ≤ b) : Height p b h :=
  le_trans hf (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hp))

theorem Height.mul (hf : Height p a h) (hg : Height p b k) : Height p (a+b) (h*k) := by
  unfold Height
  rw [Nat.cast_mul,Nat.cast_add,add_mul,exp_add]
  exact mul_le_mul hf hg (Nat.cast_nonneg _) (exp_pos _).le

theorem Height.add (hf : Height p a h) (hg : Height p b k) (hp : 1 ≤ p) :
    Height p (1+max a b) (h+k) := by
  have hp' := zero_le_one.trans hp
  have h₁ : (h:ℝ) ≤ exp ((max a b:ℕ)*p) := hf.mono hp' (le_max_left ..)
  have h₂ : (k:ℝ) ≤ exp ((max a b:ℕ)*p) := hg.mono hp' (le_max_right ..)
  have h₃ : 2 ≤ exp p := by linarith [Real.add_one_le_exp p]
  unfold Height
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add]
  linarith [mul_le_mul_of_nonneg_right h₃ (exp_pos ((max a b:ℕ)*p)).le]

theorem Height.pow (hf : Height p a h) (hp : 0 ≤ p) (hr : r ≤ d) :
    Height p (d*a) (h^r) := by
  refine Height.mono (a:=r*a) ?_ hp (Nat.mul_le_mul_right _ hr)
  unfold Height
  rw [Nat.cast_pow,Nat.cast_mul,mul_assoc,exp_natCast_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hf r

def solveDegree (d a : ℕ) := d.factorial + d*((d*d+d)*a)
def kernelDegree (d a : ℕ) := 2+(d+1)+d*(solveDegree d a+a)

theorem Height.solve (hf : Height p a h) (hp : 1 ≤ p) (hr : r ≤ d) :
    Height p (solveDegree d a) (rationalSolveHeight r h) := by
  have hp' := zero_le_one.trans hp
  exact (Height.bound hp (Nat.factorial_le hr)).mul
    ((hf.pow hp' (Nat.add_le_add (Nat.mul_le_mul hr hr) hr)).pow hp' hr)

theorem Height.kernel (hf : Height p a h) (hp : 1 ≤ p) (hr : r ≤ d) :
    Height p (kernelDegree d a) (rationalKernelHeight r h) :=
  ((Height.bound hp (le_refl 2)).mul (Height.bound hp (Nat.succ_le_succ hr))).mul
    (((hf.solve hp hr).mul hf).pow (zero_le_one.trans hp) hr)

end LastBlock

end
end AffineElliott
end
