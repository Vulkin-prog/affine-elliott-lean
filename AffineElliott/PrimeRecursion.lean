module

public import AffineElliott.LogDivisors
public import AffineElliott.PrimeLists

/-! # An elementary recursive approximation for the prime-factor list -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {X K : ℝ} {p m : ℕ} {f : ℕ → ℝ}

theorem prefixR_clear (hX : 1 ≤ X) (f : ℕ → ℝ) :
    (⌊X⌋₊:ℝ) * prefixR X f = ∑ n ∈ Ioc 0 ⌊X⌋₊, f n :=
  mul_div_cancel₀ _ (Nat.cast_pos.mpr (Nat.floor_pos.mpr hX)).ne'

theorem radLog_error (hX : 1 ≤ X) (hk : 0 ≤ K) (hf : ∀ n ∈ Ioc 0 ⌊X⌋₊, |f n| ≤ K) :
    |(⌊X⌋₊:ℝ) * (log X * prefixR X f) - ∑ n ∈ Ioc 0 ⌊X⌋₊, radLog n * f n| ≤
      11 * (⌊X⌋₊:ℝ) * K := by
  rw [mul_left_comm, prefixR_clear hX, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (radLog_loss hX) hk))
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hu,hv⟩ := mem_Ioc.mp hn
  have h : 0 ≤ log X - radLog n := sub_nonneg.mpr
    ((radLog_le hu).trans (log_le_log (by positivity)
      ((Nat.le_floor_iff (zero_le_one.trans hX)).mp hv)))
  rw [← sub_mul, abs_mul, abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (hf n hn) h

theorem prime_round_error (hX : 1 ≤ X) (hk : 0 ≤ K) (hf : ∀ n ∈ Ioc 0 ⌊X⌋₊, |f n| ≤ K) :
    |(⌊X⌋₊:ℝ) * (∑ p ∈ ⌊X⌋₊.primesLE, logWeight p * prefixR (X/p) (fun m => f (p*m))) -
      ∑ n ∈ Ioc 0 ⌊X⌋₊, radLog n * f n| ≤ 3 * (⌊X⌋₊:ℝ) * K := by
  rw [radLog_split, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (theta_crude _) hk))
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  have h := prefixR_clear (prime_subscale hX hp).1 (fun m => f (p*m))
  rw [Nat.floor_div_natCast] at h
  rw [← h, ← mul_assoc, mul_comm (⌊X⌋₊:ℝ), ← mul_assoc, ← sub_mul, abs_mul]
  exact mul_le_mul (rounded_weight X (Nat.mem_primesLE.mp hp).2) (subscale_bound hX hp hf)
    (abs_nonneg _) (log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le))

theorem weighted_prime_step (hX : 1 ≤ X) (hk : 0 ≤ K) (hf : ∀ n ∈ Ioc 0 ⌊X⌋₊, |f n| ≤ K) :
    |log X * prefixR X f -
      ∑ p ∈ ⌊X⌋₊.primesLE, logWeight p * prefixR (X/p) (fun m => f (p*m))| ≤ 14*K := by
  have h : (0:ℝ) < ⌊X⌋₊ := Nat.cast_pos.mpr (Nat.floor_pos.mpr hX)
  apply le_of_mul_le_mul_left _ h
  rw [← abs_of_pos h, ← abs_mul, mul_sub]
  apply (abs_sub_le _ (∑ n ∈ Ioc 0 ⌊X⌋₊, radLog n * f n) _).trans
  rw [abs_sub_comm (∑ n ∈ Ioc 0 ⌊X⌋₊, radLog n * f n), abs_of_pos h]
  exact (add_le_add (radLog_error hX hk hf) (prime_round_error hX hk hf)).trans_eq (by ring)

theorem primeProfile_break (hX : 1 < X) (hp : p ∈ ⌊X⌋₊.primesLE) (hm : m ∈ Ioc 0 ⌊X/p⌋₊) :
    primeProfile X (p*m) = stick (log p / log X) (primeProfile (X/p) m) := by
  have h₁ := (Nat.mem_primesLE.mp hp).2
  have h₂ := (prime_subscale hX.le hp).1
  rw [primeProfile_mul hX.le h₁ (mem_Ioc.mp hm).1, stick]
  rcases h₂.eq_or_lt with h|h
  · rw [← h, Nat.floor_one] at hm
    have hm' : m = 1 := by simp at hm; omega
    simp [hm']
  · have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr h₁.pos
    have e : log (X/p) / log X = 1 - log p / log X := by
      rw [log_div (by linarith) hp'.ne', sub_div, div_self (log_pos hX).ne']
    rw [primeProfile_rescale h X, e]

def listMean (X : ℝ) (F : Profile → ℝ) := prefixR X (fun n => F (primeProfile X n))

theorem listMean_bound (hX : 1 < X) {F : Profile → ℝ} (hf : RLip K F) (hk : 0 ≤ K)
    (h0 : F 0 = 0) : |listMean X F| ≤ K := by
  apply prefixR_bound hX.le
  intro n hn
  obtain ⟨h,h'⟩ := mem_Ioc.mp hn
  simpa [h0] using hf.ball hk (primeProfile_small hX h
    ((Nat.le_floor_iff (by linarith : 0 ≤ X)).mp h'))

theorem listMean_rec (hX : 1 < X) {F : Profile → ℝ} (hf : RLip K F) (hk : 0 ≤ K)
    (h0 : F 0 = 0) :
    |log X * listMean X F - ∑ p ∈ ⌊X⌋₊.primesLE,
      logWeight p * listMean (X/p) (F ∘ stick (log p/log X))| ≤ 14*K := by
  have h := weighted_prime_step (f := fun n => F (primeProfile X n)) hX.le hk (by
    intro n hn
    obtain ⟨h,h'⟩ := mem_Ioc.mp hn
    simpa [h0] using hf.ball hk (primeProfile_small hX h
      ((Nat.le_floor_iff (by linarith : 0 ≤ X)).mp h')))
  unfold listMean
  convert h using 3
  refine sum_congr rfl fun p hp => congrArg (logWeight p * ·) ?_
  unfold prefixR
  refine congrArg (· / (⌊X/p⌋₊:ℝ)) (sum_congr rfl fun m hm => ?_)
  exact congrArg F (primeProfile_break hX hp hm).symm

end
end AffineElliott
end
