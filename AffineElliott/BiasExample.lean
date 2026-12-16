module

public import AffineElliott.PersistentBias

/-! # A completely multiplicative phase with prime bias of square root size -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
namespace Bias.Example

/-- Reciprocals of the primes strictly below the index. -/
def weight (n : ℕ) : ℝ := if n.Prime then 1/(n:ℝ) else 0

def total (n : ℕ) : ℝ := ∑ p ∈ range n, weight p

def x (n : ℕ) := 1 / (√(1+total (n+1)) + √(1+total n))

def y (n : ℕ) := √(1 - x n ^ 2)

/-- Choose the sign of the next imaginary increment towards zero. -/
def balance : ℕ → ℝ
  | 0 => 0
  | n+1 => balance n + (if balance n ≤ 0 then y n else -y n) * weight n

def unit (n : ℕ) : ℂ := ⟨x n,if balance n ≤ 0 then y n else -y n⟩

def signal : ℕ → ℂ := fromPrimes unit

theorem weight_mem (n : ℕ) : 0 ≤ weight n ∧ weight n ≤ 1/2 := by
  unfold weight
  split
  · next h =>
    exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast h.two_le)⟩
  · norm_num

theorem nonneg (n : ℕ) : 0 ≤ total n := sum_nonneg fun p _ => (weight_mem p).1

theorem x_mem (n : ℕ) : 0 < x n ∧ x n ≤ 1/2 := by
  have hp (k) := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (nonneg k) : 1 ≤ 1 + total k)
  have h : 2 ≤ √(1+total (n+1)) + √(1+total n) := by linarith [hp (n+1),hp n]
  exact ⟨one_div_pos.mpr (by linarith),one_div_le_one_div_of_le (by norm_num) h⟩

theorem phase : Phase signal := by
  refine fromPrimes_phase fun n _ => ?_
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,Complex.sq_norm,Complex.normSq_apply]
  obtain ⟨h₁,h₂⟩ := x_mem n
  have he : (y n)^2 = 1-(x n)^2 := Real.sq_sqrt (by nlinarith)
  simp only [unit]
  split <;> nlinarith

theorem x_step (n : ℕ) :
    x n * weight n = √(1+total (n+1)) - √(1+total n) := by
  have hp (k) : 0 < 1 + total k := by linarith [nonneg k]
  have ht : total (n+1) = total n + weight n := sum_range_succ _ _
  have hm : 0 < √(1+total (n+1)) + √(1+total n) :=
    add_pos (Real.sqrt_pos.mpr (hp _)) (Real.sqrt_pos.mpr (hp _))
  rw [x,div_mul_eq_mul_div,one_mul,div_eq_iff hm.ne',mul_comm,← sq_sub_sq,
    Real.sq_sqrt (hp _).le,Real.sq_sqrt (hp _).le]
  linarith

theorem balanced (n : ℕ) : |balance n| ≤ 1/2 := by
  induction n with
  | zero => norm_num [balance]
  | succ n h =>
    have hy : 0 ≤ y n := Real.sqrt_nonneg _
    have hy' : y n ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
    obtain ⟨hw,hw'⟩ := weight_mem n
    have hl := mul_nonneg hy hw
    have hu := (mul_le_of_le_one_left hw hy').trans hw'
    rw [abs_le] at h ⊢
    rw [balance]
    split <;> constructor <;> linarith

theorem vector (n : ℕ) :
    (∑ p ∈ range n, unit p * (weight p:ℂ)) =
      (⟨√(1+total n)-1,balance n⟩:ℂ) := by
  induction n with
  | zero => simp [total,balance,Complex.ext_iff]
  | succ n ih =>
    rw [sum_range_succ,ih]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
        sub_zero,unit]
      linarith [x_step n]
    · simp [unit,balance]

def principal : ℕ → ℂ := twist (1 : DirichletCharacter ℂ 1) 0

theorem prime_value (X : ℝ) :
    value signal principal X =
      (⟨√(1 + ∑ p ∈ primes X, 1/(p:ℝ))-1,balance (⌊X⌋₊+1)⟩:ℂ) := by
  have he : total (⌊X⌋₊+1) = ∑ p ∈ primes X, 1/(p:ℝ) := by
    rw [primes,sum_filter]
    rfl
  rw [← he,← vector,value,integral,primes,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  by_cases h : p.Prime
  · simp [signal,fromPrimes_prime _ h,h,weight,principal,twist,
      MulChar.one_apply ((ZMod.isUnit_iff_coprime p 1).mpr (by simp)),div_eq_mul_inv]
  · simp [weight,h]

theorem costs : ∀ᶠ X : ℝ in atTop,
    1/4 * √(log (log X)) ≤ ‖value signal principal X‖ ∧
    ‖value signal principal X‖ ≤ 2 * √(log (log X)) ∧
    log (log X)/4 ≤ distSq signal principal X := by
  obtain ⟨C,hC⟩ := prefix_mertens
  filter_upwards [eventually_ge_atTop 2,loglog_grows.eventually_ge_atTop (2*C),
    loglog_grows.eventually_ge_atTop 64] with X hx hc hl
  let T := ∑ p ∈ primes X, 1/(p:ℝ)
  let R := log (log X)
  change 64 ≤ R at hl
  change 2*C ≤ R at hc
  obtain ⟨h₁,h₂⟩ := abs_le.mp (show |T-R| ≤ C from hC X hx)
  have hR : 0 ≤ R := by linarith
  have ha : 8 ≤ √R := Real.le_sqrt_of_sq_le (by linarith)
  have hu : √(1+T) ≤ 2*√R := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt hR]
    constructor <;> linarith
  have hd : 1/2*√R ≤ √(1+T) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow,Real.sq_sqrt hR]
    linarith
  have he : (value signal principal X).re = T - distSq signal principal X := by
    unfold T
    rw [value,integral,Complex.re_sum,distSq,← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← Complex.ofReal_natCast,Complex.div_ofReal_re]
    ring
  rw [prime_value] at he ⊢
  change √(1+T)-1 = T - distSq signal principal X at he
  refine ⟨le_trans ?_ (Complex.re_le_norm _),
    (Complex.norm_le_abs_re_add_abs_im _).trans ?_,?_⟩
  · change 1/4 * √R ≤ √(1+T)-1
    linarith
  · change |√(1+T)-1| + |balance (⌊X⌋₊+1)| ≤ 2*√R
    rw [abs_of_nonneg (show 0 ≤ √(1+T)-1 by linarith)]
    linarith [balanced (⌊X⌋₊+1)]
  · change R/4 ≤ _
    nlinarith [Real.sq_sqrt hR]

theorem persistent : PersistentBias signal principal :=
  ⟨1/4,by norm_num,costs.mono fun _ h => h.1⟩

theorem not_thin : ¬ThinDistance signal principal := by
  intro h
  obtain ⟨X,hd,hc,hx⟩ := ((h (1/8) (by norm_num)).and
    (costs.and (loglog_grows.eventually_gt_atTop 0))).exists
  linarith [hc.2.2]

theorem strong (hGRH : DirichletLNonvanishingRightOfHalf) : Strong signal := by
  apply (strong_iff_of_bias hGRH phase.1.disk one_pos
    DirichletCharacter.isPrimitive_one_level_one persistent).mpr
  intro B
  obtain ⟨X,hx,h⟩ := (costs.and (loglog_grows.eventually_gt_atTop (4*B))).exists
  exact ⟨X,lt_of_lt_of_le (by linarith : B < log (log X)/4) hx.2.2⟩

end Bias.Example

end
end AffineElliott
end
