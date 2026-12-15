module

public import AffineElliott.Factors

/-! # Prime support, products and uniqueness of the small part -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {y z : ℝ} {n m : ℕ}

theorem factor_smooth (y : ℝ) (n p : ℕ) :
    (smooth y n).factorization p = if (p:ℝ) ≤ y then n.factorization p else 0 := by
  unfold smooth
  rw [Nat.factorization_prod (fun q hq => pow_ne_zero _
    (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1.ne_zero)]
  change Finsupp.applyAddHom p _ = _
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply]
  by_cases h : p ∈ n.primeFactors.filter (fun q : ℕ => (q:ℝ) ≤ y)
  · rw [sum_eq_single_of_mem p h]
    · have hp := (Nat.mem_primeFactors.mp (mem_filter.mp h).1).1
      simp [Nat.factorization_pow,hp.factorization_self,(mem_filter.mp h).2]
    · intro q hq hne
      have e := (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1
      simp [Nat.factorization_pow,e.factorization,Ne.symm hne]
  · rw [sum_eq_zero]
    · split
      · rename_i hle
        have hp : p ∉ n.primeFactors := fun hp => h (mem_filter.mpr ⟨hp,hle⟩)
        symm
        rw [Nat.factorization_eq_zero_iff]
        rw [Nat.mem_primeFactors] at hp
        tauto
      · rfl
    · intro q hq
      have e := (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1
      have hne : q ≠ p := by rintro rfl; contradiction
      simp [Nat.factorization_pow,e.factorization,Ne.symm hne]

theorem factor_rough (y : ℝ) (n p : ℕ) :
    (rough y n).factorization p = if (p:ℝ) ≤ y then 0 else n.factorization p := by
  by_cases h : 0 < n
  · have e := congrArg (fun u : ℕ => u.factorization p) (parts_mul y h)
    obtain ⟨hs,hr⟩ := parts_pos y h
    simp only [Nat.factorization_mul hs.ne' hr.ne',Finsupp.add_apply,factor_smooth] at e
    by_cases hp : (p:ℝ) ≤ y <;> simp [hp] at e ⊢ <;> exact e
  · simp [show n = 0 by omega,rough]

theorem smooth_mul (y : ℝ) (hn : 0 < n) (hm : 0 < m) :
    smooth y (n*m) = smooth y n * smooth y m := by
  have hu := (parts_pos y hn).1
  have hv := (parts_pos y hm).1
  apply Nat.eq_of_factorization_eq (parts_pos y (Nat.mul_pos hn hm)).1.ne'
    (Nat.mul_pos hu hv).ne'
  intro p
  rw [factor_smooth,Nat.factorization_mul hn.ne' hm.ne',Nat.factorization_mul hu.ne' hv.ne',
    Finsupp.add_apply,Finsupp.add_apply,factor_smooth,factor_smooth]
  split <;> simp

theorem rough_mul (y : ℝ) (hn : 0 < n) (hm : 0 < m) :
    rough y (n*m) = rough y n * rough y m := by
  apply Nat.eq_of_mul_eq_mul_left (parts_pos y (Nat.mul_pos hn hm)).1
  rw [parts_mul _ (Nat.mul_pos hn hm),smooth_mul _ hn hm,mul_mul_mul_comm,
      parts_mul _ hn,parts_mul _ hm]

theorem smooth_of_le (hn : 0 < n) (h : (n:ℝ) ≤ y) : smooth y n = n := by
  refine Nat.eq_of_factorization_eq (parts_pos y hn).1.ne' hn.ne' fun p => ?_
  rw [factor_smooth]
  split
  · rfl
  · rename_i hp
    exact (Nat.factorization_eq_zero_of_not_dvd
      (fun hd => hp ((Nat.cast_le.mpr (Nat.le_of_dvd hn hd)).trans h))).symm

theorem smooth_smooth (y z : ℝ) (hn : 0 < n) :
    smooth y (smooth z n) = smooth (min y z) n := by
  refine Nat.eq_of_factorization_eq (parts_pos y (parts_pos z hn).1).1.ne'
    (parts_pos _ hn).1.ne' fun p => ?_
  simp only [factor_smooth,le_min_iff]
  split_ifs <;> tauto

theorem smooth_rough (y : ℝ) (hn : 0 < n) : smooth y (rough y n) = 1 := by
  refine Nat.eq_of_factorization_eq (parts_pos y (parts_pos y hn).2).1.ne' one_ne_zero fun p => ?_
  simp only [factor_smooth,factor_rough,Nat.factorization_one,Finsupp.zero_apply]
  split <;> rfl

theorem rough_of_small (hn : 0 < n) (hs : smooth y n = n) : rough y n = 1 := by
  apply Nat.eq_of_mul_eq_mul_left hn
  simpa [hs] using parts_mul y hn

theorem rough_of_large (hn : 0 < n) (hs : smooth y n = 1) : rough y n = n := by
  simpa [hs] using parts_mul y hn

theorem smooth_dvd (hn : 0 < n) (y : ℝ) : smooth y n ∣ n :=
  ⟨_, (parts_mul y hn).symm⟩

theorem nat_mul_one_iff : n*m = 1 ↔ n=1 ∧ m=1 :=
  ⟨fun h => ⟨Nat.eq_one_of_mul_eq_one_right h,Nat.eq_one_of_mul_eq_one_left h⟩,
    fun h => by rw [h.1,h.2,one_mul]⟩

theorem smooth_mul_eq_one (hn : 0 < n) (hm : 0 < m) :
    smooth y (n*m) = 1 ↔ smooth y n = 1 ∧ smooth y m = 1 := by
  rw [smooth_mul y hn hm,nat_mul_one_iff]

theorem smooth_mul_eq_self (hn : 0 < n) (hm : 0 < m) :
    smooth y (n*m) = n*m ↔ smooth y n = n ∧ smooth y m = m := by
  constructor
  · intro h
    have e := rough_of_small (Nat.mul_pos hn hm) h
    rw [rough_mul y hn hm,nat_mul_one_iff] at e
    exact ⟨by simpa [e.1] using parts_mul y hn, by simpa [e.2] using parts_mul y hm⟩
  · rintro ⟨h,k⟩
    rw [smooth_mul _ hn hm,h,k]

end
end AffineElliott
end
