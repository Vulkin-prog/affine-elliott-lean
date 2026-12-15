module

public import AffineElliott.RoughCount

/-! # A first-moment substitute for the smooth upper tail -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {N : ℕ} {y R : ℝ}

theorem smooth_log (hy : 1 ≤ y) {n : ℕ} (hn : 0 < n) :
    log (smooth y n) = ∑ p ∈ primes y, (n.factorization p:ℝ) * log p := by
  have e : log (smooth y n) =
      ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ y), (n.factorization p:ℝ) * log p := by
    unfold smooth
    rw [Nat.cast_prod,log_prod (by
      intro p hp
      have h := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.pos
      positivity)]
    simp [log_pow]
  rw [e]
  have hy' := zero_le_one.trans hy
  refine sum_subset ?_ ?_
  · intro p hp
    exact (primes_mem hy').mpr ⟨(Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1,
      (mem_filter.mp hp).2⟩
  · intro p hp h
    obtain ⟨e,g⟩ := (primes_mem hy').mp hp
    have hd : ¬ p ∣ n := fun h₁ => h (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨e,h₁,hn.ne'⟩,g⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hd]

theorem valuation_budget {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (n.factorization p:ℝ) ≤ 2*N/(p:ℝ) := by
  have hs : Ioc 0 N = Ico 1 (N+1) := by ext; simp; omega
  have h := Nat.factorization_factorial_le_div_pred hp N
  rw [← Finset.prod_Ico_id_eq_factorial,
    Nat.factorization_prod_apply (fun n hn => Nat.ne_of_gt (mem_Ico.mp hn).1)] at h
  rw [hs,le_div_iff₀ (Nat.cast_pos.mpr hp.pos)]
  have he : p ≤ 2 * (p-1) := by have := hp.two_le; omega
  have e : (∑ n ∈ Ico 1 (N+1), n.factorization p) * p ≤ 2*N := by
    apply (Nat.mul_le_mul h he).trans
    rw [← mul_assoc,mul_comm _ 2,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self N _)
  exact_mod_cast e

theorem smooth_log_total (hy : 1 ≤ y) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, log (smooth y n) ≤ 4*N*log y := by
  calc
    _ = ∑ p ∈ primes y, ∑ n ∈ Ioc 0 N, (n.factorization p:ℝ) * log p := by
      rw [sum_comm]
      exact sum_congr rfl fun n hn => smooth_log hy (mem_Ioc.mp hn).1
    _ ≤ 2*N * ∑ p ∈ primes y, log p / (p:ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have h := (mem_filter.mp hp).2
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (valuation_budget h N)
        (log_nonneg (by exact_mod_cast h.one_le))).trans_eq (by ring)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (log_prime_budget hy) (Nat.cast_nonneg (α:=ℝ) N)]

theorem log_width_total (hN : 0 < N) (hy : 1 ≤ y) (hl : 1 ≤ log y) :
    ∑ d ∈ largeParts y N, ((smallParts y (N/d)).card:ℝ) * (log N - log d) ≤ 6*N*log y := by
  have e := cofactor_sum y N fun d _ => log N - log d
  simp only [sum_const,nsmul_eq_mul] at e
  rw [← e]
  have h : ∑ n ∈ Ioc 0 N, (log N - log (rough y n)) =
      ∑ n ∈ Ioc 0 N, (log (smooth y n) + (log N - log n)) := by
    refine sum_congr rfl fun n hn => ?_
    have h := (mem_Ioc.mp hn).1
    obtain ⟨hu,hv⟩ := parts_pos y h
    have k := log_mul (show (0:ℝ) < _ from Nat.cast_pos.mpr hu).ne' (show (0:ℝ) < _ from Nat.cast_pos.mpr hv).ne'
    rw [← Nat.cast_mul,parts_mul _ h] at k
    linarith
  rw [h,sum_add_distrib,sum_sub_distrib,sum_const,Nat.card_Ioc,tsub_zero,nsmul_eq_mul]
  have g := Erdos970.Mertens.sum_log_ge (show 1 ≤ (N:ℝ) by exact_mod_cast hN)
  rw [Nat.floor_natCast] at g
  linarith [smooth_log_total hy N,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) N)]

/-- If the remaining prefix is exceptionally long, its cofactor mass is small.
The same estimate handles a fixed threshold and the growing one of Section 3. -/
theorem long_tail {T : Finset ℕ} (hN : 0 < N) (hy : 1 ≤ y) (hl : 1 ≤ log y)
    (hR : 0 < R) (h : ∀ d ∈ T, d ∈ largeParts y N ∧ R * log y ≤ log N - log d) :
    ∑ d ∈ T, ((smallParts y (N/d)).card:ℝ) ≤ 6/R * N := by
  have hl' := zero_lt_one.trans_le hl
  apply le_of_mul_le_mul_right _ (mul_pos hR hl')
  rw [sum_mul]
  calc
    _ ≤ ∑ d ∈ T, ((smallParts y (N/d)).card:ℝ) * (log N - log d) :=
      sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d hd).2 (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (show T ⊆ largeParts y N from fun d hd => (h d hd).1)
      fun d hd _ => mul_nonneg (by positivity) (sub_nonneg.mpr (log_le_log
        (Nat.cast_pos.mpr (mem_large.mp hd).1.1) (Nat.cast_le.mpr (mem_large.mp hd).1.2)))
    _ ≤ _ := log_width_total hN hy hl
    _ = _ := by field_simp

end
end AffineElliott
end
