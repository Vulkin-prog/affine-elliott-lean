module

public import AffineElliott.CharCut
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! # Positive Euler majorant for the smooth-part moments -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {n m k p : ℕ} {z r : ℝ}

def smoothMoment (k : ℕ) (r : ℝ) (n : ℕ) := divisorCount n ^ (2*k) * (n:ℝ)^r

def rankinWeight (z : ℝ) (k : ℕ) (r : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if smooth z n = n then smoothMoment k r n / n else 0, by simp⟩

theorem moment_nonneg (k : ℕ) (r : ℝ) (n : ℕ) : 0 ≤ smoothMoment k r n := by
  unfold smoothMoment divisorCount
  positivity

theorem rankin_nonneg (z : ℝ) (k : ℕ) (r : ℝ) (n : ℕ) : 0 ≤ rankinWeight z k r n := by
  simp only [rankinWeight,ArithmeticFunction.coe_mk]
  exact ite_nonneg (div_nonneg (moment_nonneg _ _ _) (Nat.cast_nonneg _)) le_rfl

theorem rankin_mult (z : ℝ) (k : ℕ) (r : ℝ) : (rankinWeight z k r).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · simp [rankinWeight,smooth_one,smoothMoment,divisorCount]
  intro n m hn hm he
  have e := smooth_mul_eq_self (y:=z) (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hm)
  simp only [rankinWeight,ArithmeticFunction.coe_mk,e]
  split_ifs with h h₁ h₂ <;> simp_all only [zero_mul,mul_zero,and_true,
    and_self,not_true_eq_false,and_false,not_false_eq_true]
  rw [smoothMoment,smoothMoment,smoothMoment,divisorCount,he.card_divisors_mul,
    Nat.cast_mul,Nat.cast_mul,mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    mul_pow,mul_mul_mul_comm,div_mul_div_comm]
  rfl

theorem prime_moment (hp : p.Prime) (i k : ℕ) (r : ℝ) :
    smoothMoment k r (p^i) / (↑(p^i):ℝ) =
      ((i:ℝ)+1)^(2*k) * ((p:ℝ)^r / p)^i := by
  rw [smoothMoment,divisorCount,Nat.divisors_prime_pow hp,card_map,card_range,
    Nat.cast_add,Nat.cast_one,Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _),
    mul_comm (i:ℝ) r,Real.rpow_mul_natCast (Nat.cast_nonneg _),div_pow,mul_div_assoc]

theorem above_power (hp : p.Prime) (h : z < p) (i k : ℕ) (r : ℝ) :
    rankinWeight z k r (p^(i+1)) = 0 := by
  have he : smooth z (p^(i+1)) ≠ p^(i+1) := by
    rw [ne_eq,pow_succ,smooth_mul_eq_self (pow_pos hp.pos _) hp.pos]
    simp [smooth_prime _ hp,not_le.mpr h,hp.ne_one.symm]
  simp [rankinWeight,he]

def rankinConstant (k : ℕ) : ℝ :=
  4 * ∑' n : ℕ, (n:ℝ)^(2*k) * (3/4:ℝ)^n

theorem rankinConstant_nonneg (k : ℕ) : 0 ≤ rankinConstant k := by
  unfold rankinConstant
  exact mul_nonneg (by norm_num) (tsum_nonneg fun n => by positivity)

theorem prime_tilt (hp : p.Prime) (h : (p:ℝ) ≤ z) (hr : 0 ≤ r) (ht : r * log z ≤ 1/4) :
    (p:ℝ)^r ≤ 3/2 ∧ (p:ℝ)^r / p ≤ 3/4 := by
  have hb : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : (0:ℝ) < p := by linarith
  have e : (p:ℝ)^r ≤ 3/2 := by
    rw [rpow_def_of_pos hpos,mul_comm]
    refine (exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (log_le_log hpos h) hr).trans ht)).trans ?_
    exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  exact ⟨e,(div_le_iff₀ hpos).mpr (by linarith)⟩

theorem rankin_local (k : ℕ) (hr : 0 ≤ r) (ht : r * log z ≤ 1/4)
    (p : ℕ) (hp : p.Prime) (a : ℕ) :
    ∑ i ∈ range (a+1), rankinWeight z k r (p^i) ≤
      exp (if (p:ℝ) ≤ z then rankinConstant k / p else 0) := by
  rw [sum_range_succ',pow_zero,(rankin_mult z k r).map_one]
  split
  case isFalse h => simp [above_power hp (lt_of_not_ge h)]
  rename_i h
  apply le_trans _ (add_one_le_exp _)
  apply add_le_add_left
  let f (i : ℕ) := (i:ℝ)^(2*k) * (3/4:ℝ)^i
  have hs : Summable f := summable_pow_mul_geometric_of_norm_lt_one _
    (by norm_num : ‖(3/4:ℝ)‖ < 1)
  have hu := prime_tilt hp h hr ht
  calc
    _ ≤ ∑ i ∈ range a, 4 * f (i+2) / p := by
      refine sum_le_sum fun i _ => ?_
      change (if _ then _ else _) ≤ _
      split
      · rw [prime_moment hp,pow_succ (_ / _),← mul_div_assoc,← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have hh : 0 ≤ (p:ℝ)^r / p := by positivity
        calc
          _ ≤ (((i+1:ℕ):ℝ)+1)^(2*k) * (3/4:ℝ)^i * (3/2) := by
            rw [← mul_assoc]
            gcongr ?_ * ?_ ^ i * ?_ <;> first | exact hu.1 | exact hu.2
          _ ≤ _ := by
            unfold f
            rw [pow_add]
            push_cast
            rw [show (i:ℝ) + 1 + 1 = i + 2 by ring]
            nlinarith [show 0 ≤ ((i:ℝ)+2)^(2*k)*(3/4:ℝ)^i by positivity]
      · unfold f; positivity
    _ ≤ _ := by
      rw [← sum_div,← mul_sum]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
      rw [← sum_image (show Set.InjOn (·+2 : ℕ → ℕ) _ from fun _ _ _ _ e => Nat.add_right_cancel e)]
      exact hs.sum_le_tsum _ (fun n _ => by unfold f; positivity)

end
end AffineElliott
end
