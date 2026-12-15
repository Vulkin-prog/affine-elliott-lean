module

public import AffineElliott.PrimeQuadrature

/-! # Accounting for repeated primes and rounded endpoints in the weighted recursion -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- Only one weight per prime divisor, including at prime powers. -/
def radLog (n : ℕ) := ∑ p ∈ n.primeFactors, log p

def prefixR (X : ℝ) (f : ℕ → ℝ) :=
  (∑ n ∈ Ioc 0 ⌊X⌋₊, f n) / (⌊X⌋₊:ℝ)

variable {X K : ℝ} {n p : ℕ} {f : ℕ → ℝ}

theorem radLog_le (hn : 0 < n) : radLog n ≤ log n := by
  have hp : 0 < ∏ p ∈ n.primeFactors, p :=
    prod_pos (fun _ h => (Nat.mem_primeFactors.mp h).1.pos)
  have h := log_le_log (show (0:ℝ) < ↑(∏ p ∈ n.primeFactors, p) by exact_mod_cast hp)
    (Nat.cast_le.mpr (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)))
  rw [Nat.cast_prod, log_prod (by
    intro q hq
    have := (Nat.mem_primeFactors.mp hq).1.pos
    positivity)] at h
  exact h

theorem radLog_split (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 0 N, radLog n * f n =
      ∑ p ∈ N.primesLE, log p * ∑ m ∈ Ioc 0 (N/p), f (p*m) := by
  let F (p m : ℕ) := if p.Prime then log p * f (p*m) else 0
  calc
    _ = ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, F d (n/d) := by
      refine sum_congr rfl fun n _ => ?_
      have h : n.primeFactors = n.divisors.filter Nat.Prime := by
        ext p
        simp only [Nat.mem_primeFactors, Nat.mem_divisors, mem_filter]
        exact and_comm
      rw [radLog, h, sum_mul, sum_filter]
      refine sum_congr rfl fun p hp => ?_
      simp only [F, Nat.mul_div_cancel' (Nat.mem_divisors.mp hp).1]
    _ = _ := by
      rw [hyperbola, Nat.primesLE_eq_filter_Ioc_zero, sum_filter]
      refine sum_congr rfl fun p _ => ?_
      by_cases hp : p.Prime <;> simp [F,hp,mul_sum]

theorem rounded_weight (X : ℝ) (hp : p.Prime) :
    |logWeight p * ⌊X⌋₊ - log p * ↑(⌊X⌋₊/p)| ≤ log p := by
  have h := Nat.lt_floor_add_one ((⌊X⌋₊:ℝ) / p)
  rw [Nat.floor_div_natCast, Nat.floor_natCast] at h
  have h' : (((⌊X⌋₊ / p):ℕ):ℝ) ≤ ⌊X⌋₊ / (p:ℝ) := Nat.cast_div_le
  have hlog := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp.one_le)
  rw [logWeight, div_mul_eq_mul_div, mul_div_assoc, ← mul_sub, abs_mul,
    abs_of_nonneg hlog, abs_of_nonneg (sub_nonneg.mpr h')]
  exact mul_le_of_le_one_right hlog (by linarith)

theorem theta_crude (N : ℕ) : ∑ p ∈ N.primesLE, log p ≤ 3*(N:ℝ) := by
  have h := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) N)
  rw [Chebyshev.theta, Nat.floor_natCast, ← Nat.primesLE_eq_filter_Ioc_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]) (Nat.cast_nonneg _))

theorem radLog_loss (hX : 1 ≤ X) :
    ∑ n ∈ Ioc 0 ⌊X⌋₊, (log X - radLog n) ≤ 11 * (⌊X⌋₊:ℝ) := by
  let N := ⌊X⌋₊
  have h₁ : weightPrefix N * N - (∑ n ∈ Ioc 0 N, radLog n) ≤ 3 * (N:ℝ) := by
    have he := radLog_split N (fun _ => 1)
    simp only [mul_one, sum_const, Nat.card_Ioc, tsub_zero, nsmul_eq_mul] at he
    rw [he, weightPrefix, sum_mul, ← sum_sub_distrib]
    apply le_trans _ (theta_crude _)
    exact sum_le_sum fun p hp => (le_abs_self _).trans (rounded_weight X (Nat.mem_primesLE.mp hp).2)
  have h₂ : log X - weightPrefix N ≤ 8 := by linarith [(abs_le.mp (weight_mertens hX)).1]
  rw [sum_sub_distrib, sum_const, Nat.card_Ioc, tsub_zero, nsmul_eq_mul]
  change N * log X - (∑ n ∈ Ioc 0 N, radLog n) ≤ 11 * (N:ℝ)
  linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) N)]

theorem prefixR_bound (hX : 1 ≤ X) (hf : ∀ n ∈ Ioc 0 ⌊X⌋₊, |f n| ≤ K) :
    |prefixR X f| ≤ K := by
  rw [prefixR, abs_div, Nat.abs_cast, div_le_iff₀ (Nat.cast_pos.mpr (Nat.floor_pos.mpr hX))]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hf).trans_eq ?_)
  rw [sum_const, Nat.card_Ioc, tsub_zero, nsmul_eq_mul, mul_comm]

theorem prime_subscale (hX : 1 ≤ X) (hp : p ∈ ⌊X⌋₊.primesLE) :
    1 ≤ X / p ∧ ⌊X/p⌋₊ < ⌊X⌋₊ := by
  obtain ⟨h,hp⟩ := Nat.mem_primesLE.mp hp
  have h' := (Nat.le_floor_iff (zero_le_one.trans hX)).mp h
  rw [Nat.floor_div_natCast]
  exact ⟨(one_le_div (Nat.cast_pos.mpr hp.pos)).mpr h', Nat.div_lt_self
    (Nat.floor_pos.mpr hX) hp.one_lt⟩

theorem subscale_bound (hX : 1 ≤ X) (hp : p ∈ ⌊X⌋₊.primesLE)
    (hf : ∀ n ∈ Ioc 0 ⌊X⌋₊, |f n| ≤ K) :
    |prefixR (X/p) (fun m => f (p*m))| ≤ K := by
  apply prefixR_bound (prime_subscale hX hp).1
  intro m hm
  rw [Nat.floor_div_natCast] at hm
  have h := (Nat.mem_primesLE.mp hp).2.pos
  exact hf _ (mem_Ioc.mpr ⟨Nat.mul_pos h (mem_Ioc.mp hm).1,
    by rw [mul_comm]; exact (Nat.le_div_iff_mul_le h).mp (mem_Ioc.mp hm).2⟩)

end
end AffineElliott
end
