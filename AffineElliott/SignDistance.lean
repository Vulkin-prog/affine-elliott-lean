module

public import AffineElliott.PrimeSigns

/-! # Distance bounds for every realization of the prime signs -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {W : ℕ} {y X : ℝ} {f g : ℕ → ℂ}

def deficit (f : ℕ → ℂ) (y : ℝ) := ∑ p ∈ primes y, (1-‖f p‖)/(p:ℝ)

def lowLoss (W : ℕ) := 2 * ∑ p ∈ primes W, 1/(p:ℝ)

theorem lowLoss_nonneg (W : ℕ) : 0 ≤ lowLoss W := by unfold lowLoss; positivity

theorem disk_inner {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : |(a * conj b).re| ≤ 1 := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ha

theorem omit_low {u v : ℕ → ℝ} (h₁ : ∀ p ∈ primes y, u p ≤ 2)
    (h₂ : ∀ p ∈ primes y, 0 ≤ v p)
    (h : ∀ p ∈ primes y, W < p → u p ≤ v p) :
    ∑ p ∈ primes y, u p / p ≤ (∑ p ∈ primes y, v p / p) + lowLoss W := by
  let S := (primes y).filter fun p => p ≤ W
  have hs : S ⊆ primes W := by
    intro p hp
    obtain ⟨he,hl⟩ := mem_filter.mp hp
    exact (primes_mem (Nat.cast_nonneg _)).mpr ⟨(mem_filter.mp he).2,Nat.cast_le.mpr hl⟩
  have he := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℝ)) hs
    (fun _ _ _ => by positivity)
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)) _)
  unfold S
  rw [sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  split
  next hu =>
    rw [← mul_div_assoc,mul_one,← add_div]
    exact div_le_div_of_nonneg_right (by linarith [h₁ p hp,h₂ p hp]) (Nat.cast_nonneg _)
  next hu =>
    rw [mul_zero,add_zero]
    exact div_le_div_of_nonneg_right (h p hp (lt_of_not_ge hu)) (Nat.cast_nonneg _)

theorem signed_close (hf : MultiplicativeDisk f) (hy : y ≤ X) (W : ℕ) (σ : PrimeSigns X) :
    distSq (signedPhase W f σ) f y ≤ 2 * deficit f y + lowLoss W := by
  rw [distSq,deficit,mul_sum]
  simp only [← mul_div_assoc]
  refine omit_low (fun p hp => ?_) (fun p hp => ?_) ?_
  · have h := (mem_filter.mp hp).2.pos
    linarith [(abs_le.mp (disk_inner ((signed_phase W hf σ).1.2.1 _ h) (hf.2.1 _ h))).1]
  · linarith [hf.2.1 _ (mem_filter.mp hp).2.pos]
  intro p hp he
  rw [signed_prime (primes_mono hy hp),ite_eq_left he,unitChord_inner]
  nlinarith only [sq_nonneg (‖f p‖-1)]

theorem signed_fit (hf : MultiplicativeDisk f) (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    (hy : y ≤ X) (W : ℕ) (σ : PrimeSigns X) :
    distSq (signedPhase W f σ) g y ≤ 2 * distSq f g y + lowLoss W := by
  rw [distSq,distSq,mul_sum]
  simp only [← mul_div_assoc]
  refine omit_low (fun p hp => ?_) (fun p hp => ?_) ?_
  · have h := (mem_filter.mp hp).2.pos
    linarith [(abs_le.mp (disk_inner ((signed_phase W hf σ).1.2.1 _ h) (hg _ h))).1]
  · have h := (mem_filter.mp hp).2.pos
    linarith [(abs_le.mp (disk_inner (hf.2.1 _ h) (hg _ h))).2]
  intro p hp he
  have h := (mem_filter.mp hp).2.pos
  rw [signed_prime (primes_mono hy hp),ite_eq_left he]
  exact unitChord_charge (hf.2.1 _ h) (hg _ h) _

theorem disk_triangle {h : ℕ → ℂ} (hf : MultiplicativeDisk f) (hg : CompleteDisk g)
    (hh : CompleteDisk h) (y : ℝ) :
    distSq f h y ≤ 2*distSq g f y + 2*distSq g h y := by
  rw [distSq,distSq,distSq,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have pr := (mem_filter.mp hp).2.pos
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right
    (discrepancy_triangle (hg.2.1 p pr) (hf.2.1 p pr) (hh.2.1 p pr)) (by positivity)

end
end AffineElliott
end
