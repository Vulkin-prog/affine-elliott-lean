module

public import AffineElliott.SmallGap
public import AffineElliott.Agreement
public import AffineElliott.TwoSlow

/-! # Selecting one bounded multiple by a nonnegative quadratic form -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace RoughPair

def score (P : Finset ℕ) (t : ℝ) := ∑ p ∈ P, (arch t p).re / (p:ℝ)

def cost (P : Finset ℕ) (t : ℝ) := ∑ p ∈ P, (1 - (arch t p).re) / (p:ℝ)

theorem cost_eq (P : Finset ℕ) (t : ℝ) :
    cost P t = (∑ p ∈ P, 1 / (p:ℝ)) - score P t := by
  simp [cost,score,sub_div,sum_sub_distrib]

theorem score_neg (P : Finset ℕ) (t : ℝ) : score P (-t) = score P t := by
  simp [score,arch_neg]

theorem score_zero (P : Finset ℕ) : score P 0 = ∑ p ∈ P, 1 / (p:ℝ) := by
  simp [score,arch]

theorem gram_nonneg (P I : Finset ℕ) (f : ℕ → ℝ) :
    0 ≤ ∑ i ∈ I, ∑ j ∈ I, score P (f i - f j) := by
  unfold score
  simp_rw [show ∀ i, (∑ j ∈ I, ∑ p ∈ P, (arch (f i - f j) p).re / (p:ℝ)) =
      ∑ p ∈ P, ∑ j ∈ I, (arch (f i - f j) p).re / (p:ℝ) from fun _ => sum_comm]
  rw [sum_comm]
  refine sum_nonneg fun p _ => ?_
  simp_rw [arch_quotient,← sum_div,← Complex.re_sum,← mul_sum,← map_sum,← sum_mul]
  rw [Complex.mul_conj,Complex.ofReal_re]
  exact div_nonneg (Complex.normSq_nonneg _) (by positivity)

/-- An off-diagonal entry of the Gram matrix has real part at least
minus the diagonal divided by the number of other indices. -/
theorem exists_gap (P : Finset ℕ) (f : ℕ → ℝ) {M : ℕ} {δ : ℝ}
    (hδ : score P 0 < (M:ℝ)*δ) :
    ∃ i ∈ range (M+1), ∃ j ∈ range (M+1), i ≠ j ∧ -δ ≤ score P (f i - f j) := by
  by_contra! h
  let I := range (M+1)
  have hn : I.Nonempty := ⟨0,by simp [I]⟩
  have hr : ∀ i ∈ I, (∑ j ∈ I, score P (f i - f j)) < 0 := by
    intro i hi
    rw [← add_sum_erase _ _ hi,sub_self]
    have hu : (∑ j ∈ I.erase i, score P (f i - f j)) ≤ ∑ _j ∈ I.erase i, -δ :=
      sum_le_sum fun j hj => (h i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm).le
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,show I.card = M+1 from card_range _,
      Nat.add_sub_cancel] at hu
    linarith
  exact (not_lt_of_ge (gram_nonneg P I f)) (sum_neg hr hn)

/-- The integer multiplier is strictly positive. -/
theorem exists_multiple (P : Finset ℕ) (t : ℝ) {M : ℕ} {δ : ℝ}
    (hδ : score P 0 < (M:ℝ)*δ) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ M ∧ -δ ≤ score P (m*t) := by
  obtain ⟨i,hi,j,hj,hne,h⟩ := exists_gap P (fun i => i*t) hδ
  rw [mem_range] at hi hj
  rcases lt_or_gt_of_ne hne with e|e
  · refine ⟨j-i,by omega,by omega,?_⟩
    rw [Nat.cast_sub e.le,sub_mul,← score_neg,neg_sub]
    exact h
  refine ⟨i-j,by omega,by omega,?_⟩
  rw [Nat.cast_sub e.le,sub_mul]
  exact h

end RoughPair

end
end AffineElliott
end
