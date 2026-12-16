module

public import AffineElliott.AxisLine

/-! # Value and variation of the slow scalar polynomial -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Slicing
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open Chowla.StepDrop Chowla.Subdirect BCHCoordinates.Frame LastBlock PowerPhase
open scoped TensorProduct BigOperators
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d} {w : Fin d → ℕ} {H p : ℝ}

namespace Axis
variable {f : ℕ → ℝ} {n m : ℕ}

def osc (s : ℕ) : ℝ := 3*(s:ℝ) + 4

theorem osc_one (s : ℕ) : 1 ≤ osc s := by unfold osc; linarith

theorem osc_cost (s : ℕ) (hp : 1 ≤ p) :
    ((s:ℝ)+1) * ((((s:ℝ)+1) * (exp p)^s) * exp (2*p)) ≤ exp (osc s * p) := by
  have hs := add_one_le_exp (s:ℝ)
  calc
    _ ≤ exp s * ((exp s * (exp p)^s) * exp (2*p)) := by gcongr
    _ ≤ _ := by
      rw [← exp_natCast_mul,←exp_add,←exp_add,←exp_add,exp_le_exp]
      unfold osc
      linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) s) hp]

theorem value_scaled (hH : 0 < H) (s : ℕ) (f : ℕ → ℝ) (n : ℕ) :
    value s f n = ∑ j ∈ range (s+1), ((n:ℝ)/H)^j * (f j * H^j) := by
  refine sum_congr rfl fun j _ => ?_
  rw [div_pow]
  field_simp

theorem scaled_size (hH : 0 < H) (hn : (n:ℝ) ≤ exp p * H) : |(n:ℝ)/H| ≤ exp p := by
  rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)/H),div_le_iff₀ hH]
  exact hn

theorem value_bound (s : ℕ) (hp : 1 ≤ p) (hH : 0 < H)
    (hf : ∀ j, |f j| * H^j ≤ exp (2*p)) (hn : (n:ℝ) ≤ exp p * H) :
    |value s f n| ≤ exp (osc s*p) := by
  rw [value_scaled hH]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (osc_cost s hp)
  rw [show (s:ℝ) + 1 = ((range (s+1)).card:ℝ) by simp]
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro j hj
  rw [abs_mul,abs_pow,abs_mul,abs_pow,abs_of_pos hH]
  apply mul_le_mul _ (hf j) (by positivity) (by positivity)
  have hj' : j ≤ s := Nat.le_of_lt_succ (mem_range.mp hj)
  exact (pow_le_pow_left₀ (abs_nonneg _) (scaled_size hH hn) j).trans
    ((pow_le_pow_right₀ (one_le_exp (zero_le_one.trans hp)) hj').trans
      (le_mul_of_one_le_left (by positivity) (by simp)))

theorem value_diff (s : ℕ) (hp : 1 ≤ p) (hH : 0 < H)
    (hf : ∀ j, |f j| * H^j ≤ exp (2*p))
    (hn : (n:ℝ) ≤ exp p * H) (hm : (m:ℝ) ≤ exp p * H) :
    |value s f n - value s f m| ≤ |(n:ℝ)/H - m/H| * exp (osc s*p) := by
  rw [value_scaled hH,value_scaled hH,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (osc_cost s hp) (abs_nonneg _))
  rw [mul_left_comm,show (s:ℝ) + 1 = ((range (s+1)).card:ℝ) by simp,
    ←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun j hj => ?_
  have hj' : j ≤ s := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [←sub_mul,abs_mul,abs_mul,abs_pow,abs_of_pos hH,←mul_assoc,←mul_assoc,←mul_assoc,mul_assoc]
  apply mul_le_mul _ (hf j) (by positivity) (by positivity)
  apply (abs_pow_sub_pow_le _ _ _).trans
  have he : 1 ≤ exp p := one_le_exp (zero_le_one.trans hp)
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact mul_le_mul_of_nonneg_left (by simp;exact_mod_cast Nat.le_succ_of_le hj') (abs_nonneg _)
  exact (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _))
    (max_le (scaled_size hH hn) (scaled_size hH hm)) _).trans
    (pow_le_pow_right₀ he (by omega))

end Axis
end Slicing

end
end AffineElliott
end
