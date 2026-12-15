module

public import AffineElliott.TruncatedPhase

/-! # One divisor expansion for all finite primes, including conductor primes -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ArithmeticFunction (moebius)
variable {q n d : ℕ} {f : ℕ → ℂ} {z : ℝ}

def charFun (χ : DirichletCharacter ℂ q) := arithmetic fun n => χ n

def charInv (χ : DirichletCharacter ℂ q) :=
  (moebius : ArithmeticFunction ℂ).pmul (charFun χ)

def charCoeff (χ : DirichletCharacter ℂ q) (f : ℕ → ℂ) := arithmetic f * charInv χ

theorem conv_at (F G : ArithmeticFunction ℂ) (n : ℕ) :
    (F * G) n = ∑ d ∈ n.divisors, F d * G (n/d) :=
  ArithmeticFunction.mul_apply.trans (Nat.sum_divisorsAntidiagonal (fun x y => F x * G y))

theorem div_pos_mem (hd : d ∈ n.divisors) : 0 < n/d :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
    (Nat.mem_divisors.mp hd).1) (Nat.pos_of_mem_divisors hd)

theorem charFun_pos (χ : DirichletCharacter ℂ q) (hn : 0 < n) : charFun χ n = χ n :=
  arithmetic_pos _ hn

theorem charFun_mult (χ : DirichletCharacter ℂ q) : (charFun χ).IsMultiplicative :=
  arithmetic_mult (CompleteDisk.disk
    ⟨by simp, fun _ _ => χ.norm_le_one _,fun _ _ _ _ => by simp⟩)

theorem charCoeff_mult (χ : DirichletCharacter ℂ q) (hf : MultiplicativeDisk f) :
    (charCoeff χ f).IsMultiplicative :=
  (arithmetic_mult hf).mul (ArithmeticFunction.isMultiplicative_moebius.intCast.pmul
    (charFun_mult χ))

theorem charInv_mul (χ : DirichletCharacter ℂ q) : charInv χ * charFun χ = 1 := by
  ext n
  rw [conv_at]
  have e : (∑ d ∈ n.divisors, charInv χ d * charFun χ (n/d)) =
      (∑ d ∈ n.divisors, muC d) * χ n := by
    rw [sum_mul]
    refine sum_congr rfl fun d hd => ?_
    rw [charInv,ArithmeticFunction.pmul_apply,ArithmeticFunction.intCoe_apply,
      charFun_pos _ (Nat.pos_of_mem_divisors hd),charFun_pos _ (div_pos_mem hd),
      mul_assoc,← map_mul,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
    rfl
  rw [e,mu_sum,ArithmeticFunction.one_apply]
  split <;> simp_all

theorem char_expand (χ : DirichletCharacter ℂ q) (f : ℕ → ℂ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, charCoeff χ f d * χ (n/d : ℕ) = f n := by
  have he : charCoeff χ f * charFun χ = arithmetic f := by
    rw [charCoeff,mul_assoc,charInv_mul,mul_one]
  rw [← arithmetic_pos f hn,← he,conv_at]
  exact sum_congr rfl fun _ hd => by rw [charFun_pos _ (div_pos_mem hd)]

/-- Agreement on prime powers above z is sufficient for the expansion. -/
def MatchesAbove (χ : DirichletCharacter ℂ q) (f : ℕ → ℂ) (z : ℝ) :=
  MultiplicativeDisk f ∧ ∀ p : ℕ, p.Prime → z < p → ∀ a : ℕ, f (p^a) = χ (p^a : ℕ)

theorem coeff_smooth {χ : DirichletCharacter ℂ q} (hf : MatchesAbove χ f z)
    (hn : 0 < n) (h : charCoeff χ f n ≠ 0) : smooth z n = n := by
  refine smooth_of_support hn fun p hp => ?_
  by_contra! hg
  have pr := (Nat.mem_primeFactors.mp hp).1
  have he : charCoeff χ f (p ^ n.factorization p) = 0 := by
    have hu : charCoeff χ f (p ^ n.factorization p) =
        (charFun χ * charInv χ) (p ^ n.factorization p) := by
      rw [charCoeff,conv_at,conv_at]
      refine sum_congr rfl fun d hd => ?_
      rw [arithmetic_pos _ (Nat.pos_of_mem_divisors hd), charFun_pos _ (Nat.pos_of_mem_divisors hd)]
      obtain ⟨a,_,rfl⟩ := (Nat.dvd_prime_pow pr).mp (Nat.mem_divisors.mp hd).1
      rw [hf.2 p pr hg]
    rw [hu,mul_comm,charInv_mul,ArithmeticFunction.one_apply,ite_eq_right
      (one_lt_pow₀ pr.one_lt (prime_power_pos hp).ne').ne']
  rw [mult_product (charCoeff_mult χ hf.1) hn] at h
  exact h (prod_eq_zero hp he)

def divisorCount (n : ℕ) : ℝ := n.divisors.card

theorem coeff_norm (χ : DirichletCharacter ℂ q) (hf : MultiplicativeDisk f) (n : ℕ) :
    ‖charCoeff χ f n‖ ≤ divisorCount n := by
  rw [charCoeff,conv_at]
  apply (norm_sum_le _ _).trans
  refine (sum_le_card_nsmul _ _ 1 ?_).trans_eq (by simp [divisorCount])
  intro d hd
  rw [arithmetic_pos _ (Nat.pos_of_mem_divisors hd),charInv,ArithmeticFunction.pmul_apply,
    ArithmeticFunction.intCoe_apply,charFun_pos _ (div_pos_mem hd),norm_mul,norm_mul]
  exact (mul_le_of_le_one_left (by positivity) (hf.2.1 _ (Nat.pos_of_mem_divisors hd))).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans (mu_norm _))

end
end AffineElliott
end
