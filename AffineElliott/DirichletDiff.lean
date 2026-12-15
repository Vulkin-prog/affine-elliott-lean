module

public import AffineElliott.TwistedMean

/-! # Divisor coefficients for multiplicative factors -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ArithmeticFunction (moebius zeta)
variable {f : ℕ → ℂ} {n p d a : ℕ}

/-- The zero extension as an arithmetic function. -/
def arithmetic (f : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨positivePart f,by simp [positivePart]⟩

theorem arithmetic_pos (f : ℕ → ℂ) (hn : 0 < n) : arithmetic f n = f n := by
  change positivePart f n = _
  simp [positivePart,hn.ne']

theorem arithmetic_mult (hf : MultiplicativeDisk f) : (arithmetic f).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨(arithmetic_pos f one_pos).trans hf.1,?_⟩
  intro m n hm hn e
  have hm' := Nat.pos_of_ne_zero hm
  have hn' := Nat.pos_of_ne_zero hn
  rw [arithmetic_pos f (Nat.mul_pos hm' hn'),arithmetic_pos f hm',arithmetic_pos f hn',
    hf.2.2 _ _ hm' hn' e]

/-- Dirichlet convolution with the Möbius function. -/
def diffFun (f : ℕ → ℂ) := arithmetic f * (moebius : ArithmeticFunction ℂ)

def diffCoeff (f : ℕ → ℂ) (n : ℕ) : ℂ := diffFun f n

theorem diff_mult (hf : MultiplicativeDisk f) : (diffFun f).IsMultiplicative :=
  (arithmetic_mult hf).mul ArithmeticFunction.isMultiplicative_moebius.intCast

theorem diff_sum (f : ℕ → ℂ) (hn : 0 < n) : ∑ d ∈ n.divisors, diffCoeff f d = f n := by
  unfold diffCoeff diffFun
  rw [← ArithmeticFunction.coe_mul_zeta_apply,mul_assoc,ArithmeticFunction.coe_moebius_mul_coe_zeta,
    mul_one,arithmetic_pos f hn]

theorem diff_one (hf : MultiplicativeDisk f) : diffCoeff f 1 = 1 := (diff_mult hf).map_one

theorem diff_prime_pow (f : ℕ → ℂ) (hp : p.Prime) (a : ℕ) :
    diffCoeff f (p^(a+1)) = f (p^(a+1)) - f (p^a) := by
  have h := diff_sum f (pow_pos hp.pos (a+1))
  have g := diff_sum f (pow_pos hp.pos a)
  rw [Nat.sum_divisors_prime_pow hp,sum_range_succ] at h
  rw [Nat.sum_divisors_prime_pow hp] at g
  rw [g] at h
  exact eq_sub_of_add_eq (by rwa [add_comm])

theorem diff_prime_norm (hf : Phase f) (hp : p.Prime) (ha : 0 < a) :
    ‖diffCoeff f (p^a)‖ = ‖f p - 1‖ := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [diff_prime_pow _ hp,pow_succ,hf.1.2.2 _ _ (pow_pos hp.pos _) hp.pos,
    ← mul_sub_one,norm_mul,hf.2 _ (pow_pos hp.pos _),one_mul]

theorem mult_product {R : Type*} [CommMonoidWithZero R] {F : ArithmeticFunction R}
    (hf : F.IsMultiplicative) (hn : 0 < n) :
    F n = ∏ p ∈ n.primeFactors, F (p^n.factorization p) := by
  simpa only [Finsupp.prod,Nat.support_factorization] using hf.multiplicative_factorization F hn.ne'

theorem prime_power_pos (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))

theorem diff_product (hf : MultiplicativeDisk f) (hn : 0 < n) :
    diffCoeff f n = ∏ p ∈ n.primeFactors, diffCoeff f (p^n.factorization p) :=
  mult_product (diff_mult hf) hn

theorem diff_norm (hf : Phase f) (hn : 0 < n) :
    ‖diffCoeff f n‖ = ∏ p ∈ n.primeFactors, ‖f p - 1‖ := by
  rw [diff_product hf.1.disk hn,norm_prod]
  exact prod_congr rfl fun p hp =>
    diff_prime_norm hf (Nat.mem_primeFactors.mp hp).1 (prime_power_pos hp)

theorem diff_support (hf : Phase f) (hn : 0 < n)
    (h : diffCoeff f n ≠ 0) (hp : p ∈ n.primeFactors) : f p ≠ 1 := by
  have e := (norm_ne_zero_iff.mpr h)
  rw [diff_norm hf hn] at e
  intro hh
  exact e (prod_eq_zero hp (by simp [hh]))

theorem diff_abs_bound (hf : MultiplicativeDisk f) (hn : 0 < n) :
    ‖diffCoeff f n‖ ≤ 2^n.primeFactors.card := by
  rw [diff_product hf hn,norm_prod,← prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
  have pr := (Nat.mem_primeFactors.mp hp).1
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (prime_power_pos hp).ne'
  rw [ha,diff_prime_pow _ pr]
  exact (norm_sub_le _ _).trans ((add_le_add (hf.2.1 _ (pow_pos pr.pos _))
    (hf.2.1 _ (pow_pos pr.pos _))).trans_eq (by norm_num))

end
end AffineElliott
end
