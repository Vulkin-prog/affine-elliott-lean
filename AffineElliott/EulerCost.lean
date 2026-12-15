module

public import AffineElliott.DirichletDiff

/-! # Factorial majorant for weighted divisor expansions -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {f : ℕ → ℂ} {Y : ℝ}

theorem factorial_majorant {F : ArithmeticFunction ℝ} (hf : F.IsMultiplicative)
    (hpos : ∀ n, 0 ≤ F n) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, F n ≤
      ∏ p ∈ N.factorial.primeFactors,
        ∑ i ∈ range (N.factorial.factorization p + 1), F (p^i) := by
  have hm := hf.mul (ArithmeticFunction.isMultiplicative_zeta.natCast (R:=ℝ))
  have h := mult_product hm (Nat.factorial_pos N)
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  calc
    _ ≤ ∑ n ∈ N.factorial.divisors, F n := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun d _ _ => hpos d
      exact fun n hn => Nat.mem_divisors.mpr ⟨Nat.dvd_factorial (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2,
        (Nat.factorial_pos _).ne'⟩
    _ = _ := h.trans (prod_congr rfl (fun p hp => by
      rw [ArithmeticFunction.coe_mul_zeta_apply,Nat.sum_divisors_prime_pow (Nat.mem_primeFactors.mp hp).1]))

theorem prefix_product {F : ArithmeticFunction ℝ} (hf : F.IsMultiplicative)
    (hpos : ∀ n, 0 ≤ F n) {G : ℕ → ℝ} (hg : ∀ p : ℕ, p.Prime → 0 ≤ G p)
    (hl : ∀ p : ℕ, p.Prime → ∀ a : ℕ, ∑ i ∈ range (a+1), F (p^i) ≤ exp (G p))
    (hs : ∀ p : ℕ, p.Prime → Y < p → G p = 0) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, F n ≤ exp (∑ p ∈ primes Y, G p) := by
  apply (factorial_majorant hf hpos N).trans
  calc
    _ ≤ ∏ p ∈ N.factorial.primeFactors, exp (G p) :=
      Finset.prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => hpos _)
        (fun p hp => hl p (Nat.mem_primeFactors.mp hp).1 _)
    _ ≤ _ := by
      rw [← Real.exp_sum,exp_le_exp]
      let S := N.factorial.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ Y)
      have e : ∑ p ∈ S, G p = ∑ p ∈ N.factorial.primeFactors, G p := by
        refine sum_subset (filter_subset _ _) ?_
        exact fun p hp h => hs p (Nat.mem_primeFactors.mp hp).1
          (lt_of_not_ge fun h₁ => h (mem_filter.mpr ⟨hp,h₁⟩))
      rw [← e]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => hg p (mem_filter.mp hp).2
      intro p hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      exact (primes_mem ((Nat.cast_nonneg _).trans b)).mpr ⟨(Nat.mem_primeFactors.mp a).1,b⟩

theorem geometric_half {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/2) (n : ℕ) :
    ∑ i ∈ range n, r^i ≤ 2 := by
  have h : 0 ≤ ∑ i ∈ range n, r^i := by positivity
  linarith [geom_sum_mul r n,pow_nonneg hr n,mul_le_mul_of_nonneg_left hu h]

theorem geom_reciprocal {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ∑ i ∈ range a, 1/((p:ℝ)^(i+1)) ≤ 2/(p:ℝ) := by
  have e : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : (0:ℝ) < p := by linarith
  have k := geometric_half (show 0 ≤ 1/(p:ℝ) by positivity)
    (one_div_le_one_div_of_le (by norm_num) e) a
  simp only [pow_succ,← div_div,← sum_div]
  refine div_le_div_of_nonneg_right ?_ h.le
  simpa [div_pow] using k

def diffWeight (f : ℕ → ℂ) : ArithmeticFunction ℝ :=
  ⟨fun d => ‖diffCoeff f d‖/(d:ℝ),by simp⟩

theorem diffWeight_mult (hf : MultiplicativeDisk f) : (diffWeight f).IsMultiplicative := by
  refine ⟨show ‖diffCoeff f 1‖/(↑(1:ℕ):ℝ) = 1 by simp [diff_one hf],?_⟩
  intro n m h
  change ‖diffFun f (n*m)‖/(↑(n*m):ℝ) = ‖diffFun f n‖/n * (‖diffFun f m‖/m)
  rw [(diff_mult hf).map_mul_of_coprime h,norm_mul,Nat.cast_mul,div_mul_div_comm]

theorem diff_local (hf : Phase f) (p : ℕ) (hp : p.Prime) (a : ℕ) :
    ∑ i ∈ range (a+1), diffWeight f (p^i) ≤ exp (2 * ‖f p - 1‖ / p) := by
  rw [sum_range_succ',pow_zero,(diffWeight_mult hf.1.disk).map_one]
  apply le_trans _ (add_one_le_exp _)
  apply add_le_add_left
  calc
    _ = ‖f p - 1‖ * ∑ i ∈ range a, 1/(p:ℝ)^(i+1) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      change ‖diffCoeff f (p^(i+1))‖/((p^(i+1):ℕ):ℝ) = _
      rw [diff_prime_norm hf hp (by omega),Nat.cast_pow,← mul_div_assoc,mul_one]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (geom_reciprocal hp a) (norm_nonneg _)).trans_eq (by ring)

/-- The cutoff N may exceed Y and need not be related to the scale of the fit. -/
theorem diff_mass (hf : Phase f) (hs : ∀ p : ℕ, p.Prime → Y < p → f p = 1) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, ‖diffCoeff f d‖/d ≤ exp (∑ p ∈ primes Y, 2*‖f p - 1‖/p) := by
  refine prefix_product (diffWeight_mult hf.1.disk)
    (fun n => show 0 ≤ ‖diffCoeff f n‖/n by positivity)
    (G:=fun p => 2*‖f p - 1‖/p) (fun p _ => by positivity) (diff_local hf) ?_ N
  exact fun p hp h => by simp [hs p hp h]

end
end AffineElliott
end
