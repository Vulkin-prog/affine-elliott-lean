module

public import AffineElliott.FrameAction
public import OAI.Combinatorics.Progressions.Nilpotent.BCHUniformQuotientCharts

/-! # Axis lengths and global Lipschitz control -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace BCHCoordinates
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module QuotientGroup
open scoped TensorProduct
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d} {w : Fin d → ℕ}

namespace Frame
variable (A : Frame D w)

open NilpotentLieBCHGroup
theorem axis (i : Fin d) (r : ℝ) :
    A.logPoint (Pi.single i r) = NilpotentLieBCHGroup.realBCHLine (A.E i) r := by
  apply NilpotentLieBCHGroup.ext
  apply A.E.equivFun.injective
  change A.E.equivFun (A.E.equivFun.symm _) = A.E.equivFun (r • A.E i)
  rw [LinearEquiv.apply_symm_apply,map_smul]
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h,Pi.single_eq_of_ne]

theorem axis_length (i : Fin d) :
    coordinateL2Norm ((D.basis.baseChange ℝ).equivFun (A.E i)) = A.B := by
  have he : A.E i = (A.B:ℝ) • (D.basis.baseChange ℝ) (A.perm.symm i) := by
    rw [E,Basis.baseChange_apply,A.e_apply,A.b_apply,Basis.baseChange_apply]
    simp only [Nat.cast_smul_eq_nsmul]
    exact map_nsmul rationalLieInclusion _ _
  rw [he,map_smul,coordinateL2Norm_smul,abs_of_nonneg (Nat.cast_nonneg _)]
  simp only [coordinateL2Norm,Basis.equivFun_self]
  simp [ite_pow]

open NilpotentLieBCHGroup
variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {σ : Type*} {v : σ → ℕ}

theorem axis_control (T : D.Niltest v) (i : Fin d) (r : ℝ) (x : D.Space) :
    ‖T.observable (A.logPoint (Pi.single i r) • x) - T.observable x‖ ≤
      ((T.lipBound:ℝ) * A.B) * |r| := by
  let := D.metricSpace
  rw [←dist_eq_norm,A.axis,mul_assoc]
  apply (T.lipschitz.dist_le_mul _ _).trans
  apply mul_le_mul_of_nonneg_left _ T.lipBound.coe_nonneg
  have h := centralBCHFlow_displacement (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 (A.E i) r x
  rw [A.axis_length] at h
  exact h

theorem prefix_control (hs : 2 ≤ s) (T : D.Niltest v) (u : Fin d → ℝ)
    (m : ℕ) (x : D.Space) :
    ‖T.observable (A.logPoint (malcevToExpAux A.c u m) • x) - T.observable x‖ ≤
      ((T.lipBound:ℝ) * A.B) * ∑ i : Fin d, if i.val < m then |u i| else 0 := by
  induction m generalizing x with
  | zero => simp [A.logPoint_zero]
  | succ m ih =>
    rw [malcevToExpAux_succ]
    split
    · rename_i hm
      let j : Fin d := ⟨m, hm⟩
      have very (i : Fin d) : (if i.val < m+1 then |u i| else 0) =
          (if i.val < m then |u i| else 0) + (if i = j then |u j| else 0) := by
        by_cases hi : i = j
        · subst i
          simp [j]
        · have hij : i.val ≠ m := fun hh => hi (Fin.ext hh)
          simp [hi,show i.val < m+1 ↔ i.val < m by omega]
      simp_rw [very]
      rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),mul_add,
        A.logPoint_mul hs,mul_smul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add (ih _) (A.axis_control T j (u j) x))
    · rename_i hm
      apply (ih x).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_of_eq (sum_congr rfl fun i _ => by
        rw [ite_eq_left (show i.val < m by omega),ite_eq_left (show i.val < m+1 by omega)])

theorem lip (hs : 2 ≤ s) (T : D.Niltest v) :
    IsLeftMalcevLip A.c ((T.lipBound : ℝ) * A.B) (A.obs T) := by
  intro u x
  rw [obs,obs,A.point_mul hs]
  have h := A.prefix_control hs T u d (QuotientGroup.mk (A.point x))
  simp only [Fin.is_lt,ite_true] at h
  exact h

end Frame
end BCHCoordinates

end
end AffineElliott
end
