module

public import AffineElliott.Cap
public import AffineElliott.BandCost

/-! # Finite tail bounds for caps on prime valuations -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {W Q n N : ℕ} {P : Finset ℕ} {f g : ℕ → ℂ}

theorem square_reciprocal_tail (hW : 0 < W)
    (hp : ∀ p ∈ P, W < p) : ∑ p ∈ P, 1/(p:ℝ)^2 ≤ 1/(W:ℝ) := by
  let B := P.sup id + W
  have hs : P ⊆ Ioc W B :=
    fun p h => mem_Ioc.mpr ⟨hp p h,(show p ≤ P.sup id from le_sup (f:=id) h).trans (by simp [B])⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  have he : Ioc W B = (Ico W B).image (·+1) := by
    ext x
    rw [mem_Ioc,mem_image]
    constructor
    · rintro ⟨l,r⟩
      exact ⟨x-1,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
    rintro ⟨x,h,rfl⟩
    rw [mem_Ico] at h
    omega
  rw [he,sum_image (by intro i _ j _ h; exact Nat.add_right_cancel h)]
  have hw : W ≤ B := by simp [B]
  calc
    _ ≤ ∑ i ∈ Ico W B, (1/(i:ℝ)-1/((i+1:ℕ):ℝ)) := by
      refine sum_le_sum fun i hi => ?_
      have h := hW.trans_le (mem_Ico.mp hi).1
      rw [Nat.cast_add,Nat.cast_one]
      field_simp
      linarith
    _ = 1/(W:ℝ)-1/(B:ℝ) := by
      have h := sum_Ico_sub (fun n : ℕ => 1/(n:ℝ)) hw
      rw [← neg_sub,← h,← sum_neg_distrib]
      simp only [neg_sub]
    _ ≤ _ := sub_le_self _ (by positivity)

theorem high_power_cost (Q J : ℕ) :
    ∑ p ∈ Q.primeFactors, 1/(p:ℝ)^(J+2) ≤ 1/(2:ℝ)^J := by
  have h := square_reciprocal_tail one_pos
    (P:=Q.primeFactors) (fun _ hp => (Nat.mem_primeFactors.mp hp).1.one_lt)
  calc
    _ ≤ (∑ p ∈ Q.primeFactors, 1/(p:ℝ)^2) / 2^J := by
      rw [sum_div]
      refine sum_le_sum fun p hp => ?_
      rw [div_div,pow_add,mul_comm]
      have he : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      gcongr
    _ ≤ _ := div_le_div_of_nonneg_right (by simpa using h) (by positivity)

theorem multiples_card (N : ℕ) (hn : 0 < n) :
    ((Ioc 0 N).filter fun m => n ∣ m).card ≤ N/n := by
  have h : (Ioc 0 (N/n)).card = N/n := by simp
  rw [← h]
  refine card_le_card_of_injOn (fun m => m/n) ?_ ?_
  · intro m hm
    obtain ⟨h,e⟩ := mem_filter.mp hm
    obtain ⟨hp,hh⟩ := mem_Ioc.mp h
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp e) hn,Nat.div_le_div_right hh⟩
  · intro i hi j hj h
    exact (Nat.div_mul_cancel (mem_filter.mp hi).2).symm.trans
      ((congrArg (· * n) h).trans (Nat.div_mul_cancel (mem_filter.mp hj).2))

theorem multiples_sum (N : ℕ) (hn : 0 < n) :
    (∑ m ∈ Ioc 0 N, if n ∣ m then (1:ℝ) else 0) ≤ N/(n:ℝ) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact (Nat.cast_le.mpr (multiples_card N hn)).trans (nat_div_cast_le _ _)

theorem cap_error (Q J N : ℕ) (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    (he : ∀ n, 0 < n → BelowCap Q (J+2) n → f n = g n) :
    ∑ n ∈ Ioc 0 N, ‖f n-g n‖ ≤ 2*N / (2:ℝ)^J := by
  let A (p n : ℕ) : ℝ := if p^(J+2) ∣ n then 1 else 0
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, 2 * ∑ p ∈ Q.primeFactors, A p n := by
      refine sum_le_sum fun n hn => ?_
      have h := (mem_Ioc.mp hn).1
      have hz (p) : 0 ≤ A p n := by unfold A; split <;> simp
      by_cases hc : BelowCap Q (J+2) n
      · rw [he n h hc,sub_self,norm_zero]
        exact mul_nonneg (by norm_num) (sum_nonneg fun p _ => hz p)
      unfold BelowCap at hc
      push Not at hc
      obtain ⟨p,hp,e⟩ := hc
      have h₁ : 1 ≤ ∑ p ∈ Q.primeFactors, A p n :=
        (by simp [A,e] : 1 ≤ A p n).trans (single_le_sum (fun q _ => hz q) hp)
      linarith [norm_sub_le (f n) (g n),hf n h,hg n h]
    _ ≤ 2 * ((N:ℝ) * ∑ p ∈ Q.primeFactors, 1/(p:ℝ)^(J+2)) := by
      rw [← mul_sum,sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      simpa [A,div_eq_mul_inv] using multiples_sum N (pow_pos (Nat.mem_primeFactors.mp hp).1.pos (J+2))
    _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (high_power_cost Q J)
      (Nat.cast_nonneg N)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end
end AffineElliott
end
