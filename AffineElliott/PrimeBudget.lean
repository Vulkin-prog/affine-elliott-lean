module

public import AffineElliott.Model

/-! # An elementary prime budget for changing the cutoff -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


theorem primes_mem {p : ℕ} {Y : ℝ} (hY : 0 ≤ Y) :
    p ∈ primes Y ↔ p.Prime ∧ (p:ℝ) ≤ Y := by
  simp only [primes,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff hY,and_comm]

theorem primes_mono {X Y : ℝ} (h : X ≤ Y) : primes X ⊆ primes Y :=
  filter_subset_filter _ (range_mono (Nat.succ_le_succ (Nat.floor_mono h)))

theorem sum_factor_log {m : ℕ} (hm : 0<m) :
    (∑ p ∈ m.primeFactors, (m.factorization p:ℝ)*log p) = log m := by
  have he : ∏ p ∈ m.primeFactors, (p:ℝ)^m.factorization p = (m:ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hm.ne').symm
  have hn (p : ℕ) (hp : p ∈ m.primeFactors) : (p:ℝ)^m.factorization p ≠ 0 := by
    have h := (Nat.mem_primeFactors.mp hp).1.pos
    positivity
  simpa only [Real.log_pow] using (Real.log_prod hn).symm.trans (congrArg Real.log he)

theorem factorial_charge {p N : ℕ} (hp : p.Prime) (hle : p≤N) :
    (N:ℝ) ≤ 2 * N.factorial.factorization p * (p:ℝ) := by
  have hdiv : N/p ≤ N.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (Nat.lt_add_of_pos_right (by decide : 0<2))]
    have hi : 1 ∈ Ico 1 (Nat.log p N+2) := mem_Ico.mpr ⟨le_rfl,by omega⟩
    simpa using single_le_sum (s:=Ico 1 (Nat.log p N+2)) (f:=fun i => N / p^i)
      (fun _ _ => Nat.zero_le _) hi
  have h1 : 0<N/p := Nat.div_pos hle hp.pos
  have hw := Nat.lt_mul_div_succ N hp.pos
  exact_mod_cast (show N ≤ 2 * N.factorial.factorization p * p from
    hw.le.trans (by rw [mul_comm _ p]; exact Nat.mul_le_mul_left p (by omega)))

/-- A uniform finite substitute for the Mertens estimate in Section 1.
The proof uses only the valuations of a factorial. -/
theorem log_prime_budget {Y : ℝ} (hY : 1≤Y) :
    ∑ p ∈ primes Y, log p / (p:ℝ) ≤ 2*log Y := by
  let N := ⌊Y⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by simpa)
  have hy : (N:ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hN' : 0 < (N:ℝ) := by positivity
  have sub : primes Y ⊆ N.factorial.primeFactors := by
    intro p hp
    obtain ⟨h,hp⟩ := (primes_mem (by linarith : 0 ≤ Y)).mp hp
    exact Nat.mem_primeFactors.mpr ⟨h,Nat.dvd_factorial h.pos (Nat.le_floor hp),N.factorial_ne_zero⟩
  apply le_of_mul_le_mul_left _ hN'
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ primes Y, 2*((N.factorial.factorization p:ℝ)*log p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h,hp⟩ := (primes_mem (by linarith : 0 ≤ Y)).mp hp
      have h1 : 1≤(p:ℝ) := by exact_mod_cast h.one_le
      rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0<(p:ℝ))]
      exact (mul_le_mul_of_nonneg_right (factorial_charge h (Nat.le_floor hp)) (log_nonneg h1)).trans_eq
        (by ring)
    _ ≤ ∑ p ∈ N.factorial.primeFactors, 2*((N.factorial.factorization p:ℝ)*log p) := by
      refine sum_le_sum_of_subset_of_nonneg sub fun p hp _ => ?_
      have hu := (Nat.mem_primeFactors.mp hp).1.one_le
      have := log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast hu)
      positivity
    _ = 2*log N.factorial := by rw [← mul_sum,sum_factor_log N.factorial_pos]
    _ ≤ 2*log ((N:ℝ)^N) := by
      have h := N.factorial_pos
      gcongr
      exact_mod_cast Nat.factorial_le_pow N
    _ ≤ _ := by
      rw [log_pow]
      nlinarith [mul_le_mul_of_nonneg_left (log_le_log hN' hy) hN'.le]

/-- The reciprocal mass in a polynomial range is bounded without a limit
formula. The polynomial exponent is an explicit parameter. -/
theorem reciprocal_budget {Y Z : ℝ} {d : ℕ} (hY : 1<Y) (hyz : Y≤Z) (hz : Z≤Y^d) :
    (∑ p ∈ primes Z \ primes Y, (1:ℝ)/p) ≤ 2*d := by
  have h := log_pos hY
  have e : 0≤Y := by linarith
  have g : 0≤Z := e.trans hyz
  apply le_of_mul_le_mul_left _ h
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ primes Z \ primes Y, log p / (p:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨ht,hn⟩ := mem_sdiff.mp hp
      have hpr := ((primes_mem g).mp ht).1
      have hpy : Y < p := lt_of_not_ge fun w => hn ((primes_mem e).mpr ⟨hpr,w⟩)
      rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (log_le_log (by linarith) hpy.le) (by positivity)
    _ ≤ ∑ p ∈ primes Z, log p / (p:ℝ) := by
      refine sum_le_sum_of_subset_of_nonneg sdiff_subset fun p hp _ => ?_
      exact div_nonneg (log_nonneg (by exact_mod_cast ((primes_mem g).mp hp).1.one_le)) (by positivity)
    _ ≤ 2*log Z := log_prime_budget (by linarith)
    _ ≤ _ := by
      have hh := log_le_log (by linarith : 0<Z) hz
      rw [log_pow] at hh
      linarith

end
end AffineElliott
end
