module

public import AffineElliott.Model
public import Mathlib.Data.Nat.GCD.BigOperators

/-! # The original product is an allowed observation -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


theorem parts_mul (y : ℝ) {m : ℕ} (hm : 0<m) : smooth y m * rough y m = m := by
  unfold smooth rough
  simpa only [not_le] using (prod_filter_mul_prod_filter_not m.primeFactors
    (fun p : ℕ => (p:ℝ) ≤ y) (fun p => p ^ m.factorization p)).trans
    (Nat.prod_primeFactors_pow_factorization hm.ne').symm

theorem parts_pos (y : ℝ) {m : ℕ} (hm : 0<m) : 0<smooth y m ∧ 0<rough y m := by
  have ht : 0 < smooth y m * rough y m := by rwa [parts_mul y hm]
  exact ⟨Nat.pos_of_mul_pos_right ht, Nat.pos_of_mul_pos_left ht⟩

theorem parts_coprime (y : ℝ) (m : ℕ) : (smooth y m).Coprime (rough y m) := by
  refine Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_prod_right_iff.mpr fun q hq => ?_
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  obtain ⟨g1,g2⟩ := mem_filter.mp hq
  apply Nat.Coprime.pow
  apply (Nat.coprime_primes (Nat.mem_primeFactors.mp h1).1 (Nat.mem_primeFactors.mp g1).1).mpr
  rintro rfl
  exact not_lt_of_ge h2 g2

/-- The two factors use disjoint prime sets. Ordinary multiplicativity
therefore suffices even when some prime occurs with high multiplicity. -/
theorem split_input {f : ℕ → ℂ} (hf : MultiplicativeDisk f) (y : ℝ) {m : ℕ} (hm : 0<m) :
    f (smooth y m) * f (rough y m) = f m := by
  obtain ⟨u,v⟩ := parts_pos y hm
  rw [← hf.2.2 _ _ u v (parts_coprime y m),parts_mul _ hm]

theorem unmarked {f : ℕ → ℂ} (hf : MultiplicativeDisk f) (y : ℝ) :
    marked y f f = positivePart f := by
  funext m
  by_cases hm : m=0
  · simp [marked,positivePart,hm]
  simp [marked,positivePart,hm,split_input hf y (Nat.pos_of_ne_zero hm)]

theorem weight_one (M : ℕ) : Weight M (fun _ => 1) :=
  ⟨fun _ => rfl,fun _ => by simp⟩

theorem bounded_entry {k M : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ)
    {f : Fin k → ℕ → ℂ} {w : ℕ → ℂ} (hf : ∀ j, MultiplicativeDisk (f j)) (hw : Weight M w)
    (n : ℕ) : ‖entry a b f w n‖ ≤ 1 := by
  rw [entry,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hw.2 n)).trans ?_
  refine (Finset.norm_prod_le _ _).trans (prod_le_one₀ (fun _ _ => norm_nonneg _) ?_)
  intro i _
  rw [positivePart]
  split
  · simp
  · exact (hf i).2.1 _ (by omega)

/-- The unmarked and marked means agree exactly, including all omissions. -/
theorem plain_sum {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ)
    {f : Fin k → ℕ → ℂ} (hf : ∀ j, MultiplicativeDisk (f j))
    (y : Fin k → ℝ) (w : ℕ → ℂ) (I : Finset ℕ) :
    markedSum a b f f y w I = ∑ n ∈ I, entry a b f w n := by
  simp only [markedSum,entry,unmarked (hf _)]

end
end AffineElliott
end
