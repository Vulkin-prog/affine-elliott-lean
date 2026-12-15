module

public import AffineElliott.RankinWeight
public import AffineElliott.CapTail

/-! # Smooth-part moment bounds uniform in the sample length -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {z r : ℝ} {n N : ℕ}

theorem rankin_mass (k : ℕ) (hr : 0 ≤ r) (ht : r * log z ≤ 1/4) (hz : 0 ≤ z) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, rankinWeight z k r n ≤
      exp (rankinConstant k * ∑ p ∈ primes z, 1/(p:ℝ)) := by
  let G (p : ℕ) : ℝ := if (p:ℝ) ≤ z then rankinConstant k / p else 0
  have hg (p : ℕ) (_ : p.Prime) : 0 ≤ G p := by
    unfold G
    exact ite_nonneg (div_nonneg (rankinConstant_nonneg k) (Nat.cast_nonneg _)) le_rfl
  apply (prefix_product (rankin_mult z k r) (rankin_nonneg _ _ _) hg (rankin_local k hr ht)
    (Y:=z) (fun p _ h => ite_eq_right (not_le.mpr h)) N).trans_eq
  rw [mul_sum]
  congr 1
  exact sum_congr rfl fun p hp => by
    rw [show G p = _ from ite_eq_left ((primes_mem hz).mp hp).2,← mul_div_assoc,mul_one]

theorem rankin_domination (k : ℕ) (z r : ℝ) (hn : n ∈ Ioc 0 N) :
    smoothMoment k r (smooth z n) ≤
      ∑ d ∈ Ioc 0 N, (d:ℝ) * rankinWeight z k r d * (if d ∣ n then 1 else 0) := by
  obtain ⟨hn,hl⟩ := mem_Ioc.mp hn
  have hp := (parts_pos z hn).1
  have he : smooth z n ∈ Ioc 0 N :=
    mem_Ioc.mpr ⟨hp,(Nat.le_of_dvd hn (smooth_dvd hn z)).trans hl⟩
  refine le_trans ?_ (single_le_sum (fun d _ => mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (rankin_nonneg z k r d))
    (ite_nonneg (by norm_num : (0:ℝ) ≤ 1) le_rfl)) he)
  rw [ite_eq_left (smooth_dvd hn z),mul_one]
  simp only [rankinWeight,ArithmeticFunction.coe_mk,smooth_smooth z z hn,min_self,ite_true]
  rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hp).ne']

theorem rankin_mean (k : ℕ) (hr : 0 ≤ r) (ht : r * log z ≤ 1/4) (hz : 0 ≤ z) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, smoothMoment k r (smooth z n) ≤
      N * exp (rankinConstant k * ∑ p ∈ primes z, 1/(p:ℝ)) := by
  apply (sum_le_sum fun n hn => rankin_domination k z r hn).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (rankin_mass k hr ht hz N) (Nat.cast_nonneg _))
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have he := (mem_Ioc.mp hd).1
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (multiples_sum N he)
    (mul_nonneg (Nat.cast_nonneg d) (rankin_nonneg z k r d))).trans_eq
      (by field_simp)

end
end AffineElliott
end
