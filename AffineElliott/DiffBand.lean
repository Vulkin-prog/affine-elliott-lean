module

public import AffineElliott.EulerCost
public import AffineElliott.BandCost

/-! # Logarithmic moments of divisor coefficients and the final band -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ArithmeticFunction (vonMangoldt vonMangoldt_sum vonMangoldt_nonneg)
variable {f : ℕ → ℂ} {N a d : ℕ} {B L R : ℝ}

/-- Uniform budget for convolution tails. -/
def MassBound (f : ℕ → ℂ) (B : ℝ) : Prop :=
  ∀ N : ℕ, ∑ n ∈ Ioc 0 N, ‖diffCoeff f n‖/n ≤ B

theorem diff_remove_pow (hf : Phase f) (ha : 0 < a) {p i : ℕ} (hp : p.Prime) (hi : 0 < i) :
    ‖diffCoeff f (a*p^i)‖ ≤ 2*‖diffCoeff f a‖ := by
  rw [diff_norm hf (Nat.mul_pos ha (pow_pos hp.pos _)),Nat.primeFactors_mul ha.ne'
    (pow_pos hp.pos _).ne',Nat.primeFactors_prime_pow hi.ne' hp,union_singleton,
    diff_norm hf ha]
  by_cases h : p ∈ a.primeFactors
  · rw [insert_eq_of_mem h]; linarith [show 0 ≤ ∏ r ∈ a.primeFactors, ‖f r-1‖ by positivity]
  rw [prod_insert h]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (norm_sub_le _ _).trans (by rw [hf.2 _ hp.pos,norm_one]; norm_num)

theorem diff_remove (hf : Phase f) (ha : 0 < a) (d : ℕ) :
    ‖diffCoeff f (a*d)‖ * vonMangoldt d ≤ 2*‖diffCoeff f a‖ * vonMangoldt d := by
  by_cases h : IsPrimePow d
  · obtain ⟨p,i,hp,hi,rfl⟩ := h
    exact mul_le_mul_of_nonneg_right (diff_remove_pow hf ha (Nat.prime_iff.mpr hp) hi)
      vonMangoldt_nonneg
  simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]

theorem log_hyperbola (F : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, F n * log n =
      ∑ a ∈ Ioc 0 N, ∑ d ∈ Ioc 0 (N/a), F (a*d) * vonMangoldt d := by
  rw [← hyperbola N (fun a d => F (a*d) * vonMangoldt d)]
  refine sum_congr rfl fun n _ => ?_
  rw [← vonMangoldt_sum,← Nat.sum_div_divisors,mul_sum]
  exact sum_congr rfl fun d hd => by rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]

theorem diff_total_log (hf : Phase f) (hb : MassBound f B) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖diffCoeff f n‖ * log n ≤ 16*B*N := by
  rw [log_hyperbola]
  calc
    _ ≤ 16 * (∑ n ∈ Ioc 0 N, ‖diffCoeff f n‖/n) * N := by
      rw [mul_sum,sum_mul]
      refine sum_le_sum fun a ha => ?_
      have h := Chebyshev.psi_le_const_mul_self (show 0 ≤ (N:ℝ)/a by positivity)
      rw [Chebyshev.psi,Nat.floor_div_natCast,Nat.floor_natCast] at h
      have h₀ := (log_le_self (show (0:ℝ) ≤ 4 by norm_num))
      have he := h.trans (mul_le_mul_of_nonneg_right (by linarith : log 4 + 4 ≤ 8)
        (by positivity))
      refine (sum_le_sum (fun d _ => diff_remove hf (mem_Ioc.mp ha).1 d)).trans ?_
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)
    _ ≤ _ := by gcongr; exact hb N

theorem diff_band {T : Finset ℕ} (hf : Phase f) (hb : MassBound f B)
    (hB : 0 ≤ B) (hL : 0 < L) (hR : 0 ≤ R) (hN : 0 < N)
    (ht : ∀ d ∈ T, d ∈ Ioc 0 N ∧ L/2 ≤ log d ∧ log N - log d ≤ R) :
    ∑ d ∈ T, ‖diffCoeff f d‖/d ≤ 2*(32*B/L)*(1+R) := by
  refine band_cost (f:=fun d => ‖diffCoeff f d‖) hN hR (by positivity)
    (fun d hd => ⟨(mem_Ioc.mp (ht d hd).1).1,(mem_Ioc.mp (ht d hd).1).2,
      (ht d hd).2.2,norm_nonneg _⟩) ?_
  intro u
  apply le_of_mul_le_mul_right _ (half_pos hL)
  rw [sum_mul]
  calc
    _ ≤ ∑ d ∈ T with d ≤ u, ‖diffCoeff f d‖*log d :=
      sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (ht d (mem_filter.mp hd).1).2.1 (norm_nonneg _)
    _ ≤ ∑ d ∈ Ioc 0 u, ‖diffCoeff f d‖*log d := by
      refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun d hd _ => ?_
      · obtain ⟨e,h⟩ := mem_filter.mp hd
        exact mem_Ioc.mpr ⟨(mem_Ioc.mp (ht d e).1).1,h⟩
      · exact mul_nonneg (norm_nonneg _) (log_nonneg (by exact_mod_cast (mem_Ioc.mp hd).1))
    _ ≤ _ := (diff_total_log hf hb u).trans_eq (by field_simp; ring)

end
end AffineElliott
end
