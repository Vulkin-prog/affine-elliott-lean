module

public import AffineElliott.FrameHeight

/-! # The integral frame maps to the original quotient -/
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

def logPoint (x : Fin d → ℝ) : D.RealGroup := ⟨A.E.equivFun.symm x⟩

def point (x : Fin d → ℝ) : D.RealGroup := A.logPoint (malcevToExp A.c x)

def coords (z : D.RealGroup) := expToMalcev A.c (A.E.equivFun z.coord)

theorem point_coords (z : D.RealGroup) : A.point (A.coords z) = z := by
  unfold point coords logPoint
  rw [malcevToExp_expToMalcev (c:=A.c) A.triangular,LinearEquiv.symm_apply_apply]

theorem logPoint_zero : A.logPoint 0 = 1 := by
  unfold logPoint
  rw [map_zero]
  rfl

theorem logPoint_mul (hs : 2 ≤ s) (x y : Fin d → ℝ) :
    A.logPoint (bchCoord A.c x y) = A.logPoint x * A.logPoint y := by
  apply NilpotentLieBCHGroup.ext
  apply A.E.equivFun.injective
  change A.E.equivFun (A.E.equivFun.symm _) =
    A.E.equivFun (lieBCH s (A.E.equivFun.symm x) (A.E.equivFun.symm y))
  rw [bch_eq A.E A.triangular hs D.filtration.realification.lowerCentralSeries_eq_bot,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem point_mul (hs : 2 ≤ s) (x y : Fin d → ℝ) :
    A.point (malcevMul A.c x y) = A.point x * A.point y := by
  unfold point malcevMul
  rw [malcevToExp_expToMalcev (c:=A.c) A.triangular,A.logPoint_mul hs]

theorem logPoint_mem {x : Fin d → ℝ} (hx : IntegralVec x) :
    A.logPoint x ∈ D.realLattice := by
  obtain ⟨a,ha,rfl⟩ := A.lift_integral hx
  have hinner := bchSubgroup_inner_grid_reindex D.basis A.perm D.lattice D.inner_grid
  have hm : (⟨a⟩ : D.filtration.Group) ∈ D.lattice :=
    (bchSubgroupCoordinates_repr A.b D.lattice _).mp
      (hinner (scaledIntegerGrid_subset_of_dvd A.div ha))
  refine ⟨⟨a⟩,hm,?_⟩
  rw [logPoint,LinearEquiv.symm_apply_apply]
  rfl

theorem point_mem (hs : 2 ≤ s) (x : Fin d → ℤ) :
    A.point (fun i => (x i:ℝ)) ∈ D.realLattice :=
  A.logPoint_mem (ClosedGrid.toExp (A.closed A.triangular hs) (fun i => ⟨x i,rfl⟩))

open NilpotentLieBCHGroup
variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {σ : Type*} {v : σ → ℕ}

def obs (T : D.Niltest v) (x : Fin d → ℝ) : ℂ := T.observable (QuotientGroup.mk (A.point x))

theorem continuous_obs (T : D.Niltest v) : Continuous (A.obs T) := by
  let := D.metricSpace
  have he : Continuous A.logPoint :=
    (basisHomeomorph (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) A.E).symm.continuous
  exact T.lipschitz.continuous.comp
    (QuotientGroup.continuous_mk.comp (he.comp (continuous_malcevToExp A.c)))

theorem periodic (hs : 2 ≤ s) (T : D.Niltest v) : IsRightIntPeriodic A.c (A.obs T) := by
  intro x y
  rw [obs,obs,A.point_mul hs,QuotientGroup.mk_mul_of_mem _ (A.point_mem hs y)]

end Frame
end BCHCoordinates

end
end AffineElliott
end
