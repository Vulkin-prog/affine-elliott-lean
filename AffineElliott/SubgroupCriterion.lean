module

public import AffineElliott.KernelInduction
public import PaperLib.Dynamics.NilfactorGowers.MalcevInduction
public import AffineElliott.PairCriterion

/-! # Fixed-dimensional factorization by induction on the ambient dimension -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Slicing
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open Chowla.StepDrop LastBlock Axis.Model
open scoped TensorProduct BigOperators
variable {s d : ℕ}

/-- The constants for one interval depend only on the degree and dimension
and the maximum constant already obtained in lower dimensions. -/
theorem succ_interval {C : ℝ} (hs : 2 ≤ s) (hc : 1 ≤ C)
    (ih : ∀ e ≤ d, Progress s e C) :
    ∃ R : ℝ, 1 ≤ R ∧ Interval s (d+1) R := by
  obtain ⟨k,_,ht⟩ := QuotientGroup.coord_malcev_dichotomy_uniform s (d+1) (by omega) (by omega)
  have hu := stepRate_one hc s (d+1)
  have hv := axisCost_one s (d+1) k
  refine ⟨stepRate s (d+1) C * axisCost s (d+1) k,
    one_le_mul_of_one_le_of_one_le hu hv,?_⟩
  intro L _ _ _ _ _ _ D w hw T N p H hp hT hH hn hn' hb
  rw [mul_assoc] at hH ⊢
  have hp' := zero_le_one.trans hp
  have hH' := (exp_pos _).trans_le hH
  let q := axisCost s (d+1) k * p
  have hpq : p ≤ q := le_mul_of_one_le_left hp' hv
  by_cases ha : Avoids D T ⊤
  · exact (full_space hp' hH' hT.1 ha).mono D hH'
      (hpq.trans (le_mul_of_one_le_left (hp'.trans hpq) hu))
  obtain ⟨A⟩ := axis_of_bias hs (by omega) ht hw hp hT hH' hn hb ha
  have hTq := hT.1.mono D hpq
  obtain ⟨M⟩ := A.model hTq (hp.trans hpq)
  have hstep : Progress s (finrank ℚ A.K) C := ih _ (Nat.le_of_lt_succ M.common.dim)
  exact M.reduce hs hc hstep (hp.trans hpq) (hT.mono hpq) hH
    ((mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hpq)) hH'.le).trans hn)
    (hn'.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hpq) hH'.le))
    ((exp_le_exp.mpr (neg_le_neg hpq)).trans hb)

theorem uniform_progress (s d : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ e ≤ d, Progress s e C := by
  induction d with
  | zero =>
    obtain ⟨C,hC,h⟩ := progress_interval le_rfl (interval_zero s)
    exact ⟨C,hC,fun e he => (Nat.eq_zero_of_le_zero he).symm ▸ h⟩
  | succ d ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨R,hR,hr⟩ := succ_interval hs hC h
    obtain ⟨S,hS,hs'⟩ := progress_interval hR hr
    refine ⟨max C S,hC.trans (le_max_left _ _),fun e he => ?_⟩
    rcases he.eq_or_lt with rfl|hlt
    · exact hs'.mono (le_max_right _ _)
    exact Progress.mono (h _ (Nat.le_of_lt_succ hlt)) (le_max_left _ _)

end Slicing

namespace LastBlock

theorem fixed_subgroups : FixedSubgroups := by
  intro s d hs _
  obtain ⟨C,hC,h⟩ := Slicing.uniform_progress s (2*d) hs
  exact ⟨C,hC,Slicing.Progress.linear (h _ le_rfl)⟩

theorem fixed_pairs : FixedPairs := pairs_of_subgroups fixed_subgroups

end LastBlock

end
end AffineElliott
end
