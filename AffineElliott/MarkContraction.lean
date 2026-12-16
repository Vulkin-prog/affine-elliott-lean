module

public import AffineElliott.TerminalPower
public import Chowla.Swap.Division

/-! # First moment contraction for one prime division -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
namespace Rounding
open Chowla Chowla.Ladder Chowla.Levels.Band
open Chowla.Law (primes mem_primes)
variable {P U P' U' : Finset ℕ} {j m k a b N : ℕ} {f g : ℕ → ℝ} {A B : ℝ}

def Mean (f : ℕ → ℝ) (A : ℝ) := ∀ N : ℕ,
  ∑ i ∈ range N, |f (i+1)| ≤ A*N

theorem Mean.mono (hf : Mean f A) (h : A ≤ B) : Mean f B := fun N =>
  (hf N).trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

theorem Mean.nonneg (hf : Mean f A) : 0 ≤ A := by
  have h := hf 1
  simp only [Nat.cast_one,mul_one] at h
  exact (sum_nonneg (fun _ _ => abs_nonneg _)).trans h

theorem Mean.add (hf : Mean f A) (hg : Mean g B) : Mean (fun n => f n + g n) (A+B) := by
  intro N
  rw [add_mul]
  exact (sum_le_sum fun i _ => abs_add_le _ _).trans
    (by rw [sum_add_distrib]; exact add_le_add (hf N) (hg N))

theorem Mean.neg (hf : Mean f A) : Mean (fun n => -f n) A := by
  intro N
  simpa only [abs_neg] using hf N

theorem Mean.sub (hf : Mean f A) (hg : Mean g B) : Mean (fun n => f n - g n) (A+B) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Mean.scale (hf : Mean f A) (r : ℝ) : Mean (fun n => r*f n) (|r| * A) := by
  intro N
  simp only [abs_mul,←mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf N) (abs_nonneg r)

theorem mean_const : Mean (fun _ => 1) 1 := by intro N; simp

def Unscaled (P : Finset ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  ∑ p ∈ P, if p ∣ n then f (n/p) else 0

def Divide (P : Finset ℕ) (f : ℕ → ℝ) (n : ℕ) := (mass P)⁻¹ * Unscaled P f n

def PrimeSet (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p

theorem mass_nn (P : Finset ℕ) : 0 ≤ mass P := sum_nonneg (fun _ _ => by positivity)

theorem Mean.raw (hf : Mean f A) (hp : PrimeSet P) :
    Mean (Unscaled P f) (mass P*A) := by
  intro N
  unfold Unscaled
  refine (sum_le_sum (fun i _ => abs_sum_le_sum_abs _ _)).trans ?_
  rw [sum_comm,mass,sum_mul,sum_mul]
  refine sum_le_sum fun p h => ?_
  simp only [apply_ite abs,abs_zero]
  rw [Chowla.Swap.sum_dvd_div N p (fun n => |f n|)]
  apply (hf _).trans
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (hp p h).pos
  rw [show 1/(p:ℝ)*A*N = A*((N:ℝ)/p) by ring]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hp').mpr (by
    exact_mod_cast (Nat.div_mul_le_self N p))) hf.nonneg

theorem Mean.divide (hf : Mean f A) (hp : PrimeSet P) : Mean (Divide P f) A := by
  by_cases he : P.Nonempty
  · have hm := mass_pos hp he
    apply ((hf.raw hp).scale (mass P)⁻¹).mono
    rw [abs_of_pos (inv_pos.mpr hm),inv_mul_cancel_left₀ hm.ne']
  intro N
  simp only [Divide,Unscaled,not_nonempty_iff_eq_empty.mp he,sum_empty,mul_zero,
    abs_zero,sum_const_zero]
  exact mul_nonneg hf.nonneg (Nat.cast_nonneg _)

theorem Divide.sub (P : Finset ℕ) (f g : ℕ → ℝ) (n : ℕ) :
    Divide P (fun t => f t-g t) n = Divide P f n - Divide P g n := by
  unfold Divide Unscaled
  rw [←mul_sub,←sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun _ _ => ?_
  split <;> simp

theorem Divide.cancel (hp : PrimeSet P) (f : ℕ → ℝ) (n : ℕ) :
    mass P * Divide P f n = Unscaled P f n := by
  by_cases he : P.Nonempty
  · rw [Divide,mul_inv_cancel_left₀ (mass_pos hp he).ne']
  simp [Divide,Unscaled,not_nonempty_iff_eq_empty.mp he]

end Rounding
end LastBlock

end
end AffineElliott
end
