module

public import AffineElliott.DiffBand
public import AffineElliott.SmoothTail

/-! # A first moment for the low-prime convolution tail -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
variable {f : ℕ → ℂ} {N a d : ℕ} {B z R : ℝ}

/-- Any nonnegative sum supported on powers of a fixed prime set admits this bound.
The exponent cutoff N can be very wasteful, since the next estimate is geometric. -/
theorem prime_power_majorant {F : ℕ → ℝ} (h₀ : ∀ d, 0 ≤ F d)
    (hs : ∀ d, 0 < d → F d ≠ 0 → ∃ p ∈ primes z, ∃ i : ℕ, p^(i+1) = d) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, F d ≤ ∑ p ∈ primes z, ∑ i ∈ range N, F (p^(i+1)) := by
  let S := (Ioc 0 N).filter (fun d => F d ≠ 0)
  have he : ∑ d ∈ S, F d = ∑ d ∈ Ioc 0 N, F d := by
    refine sum_subset (filter_subset _ _) fun d hd h => ?_
    exact by_contra fun e => h (mem_filter.mpr ⟨hd,e⟩)
  let e (u : ℕ × ℕ) := u.1 ^ (u.2 + 1)
  have h : S ⊆ ((primes z) ×ˢ range N).image e := by
    intro d hd
    obtain ⟨hd,hf⟩ := mem_filter.mp hd
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hd
    obtain ⟨p,hp,i,rfl⟩ := hs d ha hf
    have k : i+1 < p^(i+1) := Nat.lt_pow_self (mem_filter.mp hp).2.one_lt
    exact mem_image.mpr ⟨(p,i),mem_product.mpr ⟨hp,mem_range.mpr (by dsimp; omega)⟩,rfl⟩
  rw [← he,← sum_product']
  refine (sum_le_sum_of_subset_of_nonneg h (fun d _ _ => h₀ d)).trans ?_
  exact sum_image_le_of_nonneg (fun _ _ => h₀ _)

theorem diff_prime_sum (hf : Phase f) (hs : ∀ p : ℕ, p.Prime → z < p → f p = 1)
    (hz : 1 ≤ z) (ha : 0 < a) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, ‖diffCoeff f (a*d)‖/((a*d:ℕ):ℝ) * vonMangoldt d ≤
      ‖diffCoeff f a‖/a * (8 * log z) := by
  let F (d : ℕ) := ‖diffCoeff f (a*d)‖/((a*d:ℕ):ℝ) * vonMangoldt d
  have h₀ (d : ℕ) : 0 ≤ F d := mul_nonneg (by positivity) vonMangoldt_nonneg
  have h₁ (d : ℕ) (hd : 0 < d) (h : F d ≠ 0) : ∃ p ∈ primes z, ∃ i : ℕ, p^(i+1) = d := by
    have h' : IsPrimePow d := by
      by_contra e
      exact h (by simp [F,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr e])
    obtain ⟨p,i,hp,hi,rfl⟩ := h'
    have pr := Nat.prime_iff.mpr hp
    have h₂ : diffCoeff f (a*p^i) ≠ 0 := fun e => h (by simp [F,e])
    have hh : p ∈ (a*p^i).primeFactors := Nat.mem_primeFactors.mpr
      ⟨pr,dvd_mul_of_dvd_right (dvd_pow_self _ hi.ne') _,(Nat.mul_pos ha hd).ne'⟩
    have e : (p:ℝ) ≤ z := le_of_not_gt (fun e =>
      diff_support hf (Nat.mul_pos ha hd) h₂ hh (hs p pr e))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact ⟨p,(primes_mem (zero_le_one.trans hz)).mpr ⟨pr,e⟩,j,rfl⟩
  apply (prime_power_majorant h₀ h₁ N).trans
  calc
    _ ≤ 4 * (‖diffCoeff f a‖/a) * ∑ p ∈ primes z, log p / p := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have pr := (mem_filter.mp hp).2
      have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast pr.one_le)
      calc
        _ ≤ ∑ i ∈ range N, (2 * ‖diffCoeff f a‖/a * log p) * (1/(p:ℝ)^(i+1)) := by
          refine sum_le_sum fun i _ => ?_
          unfold F
          rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _),
            ArithmeticFunction.vonMangoldt_apply_prime pr,Nat.cast_mul,Nat.cast_pow]
          exact (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (diff_remove_pow hf ha pr (Nat.succ_pos i)) (by positivity))
            hl).trans_eq (by ring)
        _ ≤ _ := by
          rw [← mul_sum]
          exact (mul_le_mul_of_nonneg_left (geom_reciprocal pr N) (by positivity)).trans_eq (by ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (log_prime_budget hz) (by positivity)).trans_eq (by ring)

theorem diff_moment (hf : Phase f) (hb : MassBound f B) (hz : 1 ≤ z)
    (hs : ∀ p : ℕ, p.Prime → z < p → f p = 1) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖diffCoeff f n‖/n * log n ≤ B * (8 * log z) := by
  rw [log_hyperbola]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hb N) (mul_nonneg (by norm_num) (log_nonneg hz)))
  rw [sum_mul]
  exact sum_le_sum fun a ha => diff_prime_sum hf hs hz (mem_Ioc.mp ha).1 _

theorem diff_tail {T : Finset ℕ} (hf : Phase f) (hb : MassBound f B) (hz : 1 ≤ z)
    (hs : ∀ p : ℕ, p.Prime → z < p → f p = 1) (hr : 0 < R)
    (ht : ∀ d ∈ T, d ∈ Ioc 0 N ∧ R ≤ log d) :
    ∑ n ∈ T, ‖diffCoeff f n‖/n ≤ B * (8 * log z) / R := by
  rw [le_div_iff₀ hr,sum_mul]
  apply le_trans _ (diff_moment hf hb hz hs N)
  exact (sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (ht d hd).2 (by positivity)).trans
    (sum_le_sum_of_subset_of_nonneg (fun d hd => (ht d hd).1) (fun d hd _ =>
      mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast (mem_Ioc.mp hd).1))))

end
end AffineElliott
end
