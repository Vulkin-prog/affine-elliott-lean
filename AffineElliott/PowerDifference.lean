module

public import PaperLib.Dynamics.NilfactorGowers.WeylEquidistribution
public import Mathlib.Algebra.Group.ForwardDiff

/-! # The shifted power basis and the finite difference matrix -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace PowerPhase
open AddCircle
abbrev CircleOne := AddCircle (1:ℝ)
variable {s N : ℕ} {V : ℝ}

def phase (x : Fin (s+1) → CircleOne) (n : ℤ) : CircleOne :=
  ∑ i, ((n-1)^i.val) • x i

def entry (j i : ℕ) : ℤ := (fwdDiff (1:ℤ))^[j] (fun n => n^i) (-1)

theorem entry_zero {i j : ℕ} (h : i < j) : entry j i = 0 := by
  rw [entry,fwdDiff_iter_pow_eq_zero_of_lt h]
  rfl

theorem entry_self (j : ℕ) : entry j j = j.factorial := by
  rw [entry,fwdDiff_iter_eq_factorial]
  rfl

theorem phase_diff (x : Fin (s+1) → CircleOne) (j : ℕ) (n : ℤ) :
    iterFwdDiff j (phase x) n =
      ∑ i, ((fwdDiff (1:ℤ))^[j] (fun t => t^i.val) (n-1)) • x i := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [iterFwdDiff_succ,ih,ih,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Function.iterate_succ_apply']
    simp only [fwdDiff,sub_smul,show n+1-1=n-1+1 by ring]

theorem diagonal (x : Fin (s+1) → CircleOne) (j : Fin (s+1)) :
    j.val.factorial • x j =
      iterFwdDiff j.val (phase x) 0 - ∑ i ∈ univ.filter (j < ·), entry j.val i.val • x i := by
  rw [phase_diff,zero_sub]
  change _ = ∑ i, entry j.val i.val • x i - _
  apply eq_sub_iff_add_eq.mpr
  rw [← sum_erase_add _ _ (mem_univ j),add_comm,entry_self,natCast_zsmul]
  congr 1
  refine sum_subset (fun i hi => mem_erase.mpr ⟨(mem_filter.mp hi).2.ne',mem_univ i⟩)
    fun i hi hi' => ?_
  have hij := (mem_erase.mp hi).1
  have hji : ¬ j < i := fun h => hi' (mem_filter.mpr ⟨mem_univ i,h⟩)
  rw [entry_zero (show i < j from lt_of_le_of_ne (le_of_not_gt hji) hij),zero_smul]

end PowerPhase

end
end AffineElliott
end
