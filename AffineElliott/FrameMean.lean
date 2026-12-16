module

public import AffineElliott.FrameAction

/-! # A nontrivial eigenvalue forces zero mean on the cube -/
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
variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {σ : Type*} {v : σ → ℕ}

open MeasureTheory AddCircle

theorem zero_mean (hs : 2 ≤ s) (T : D.Niltest v) {z : D.RealGroup} {u : ℂ} (hu : u ≠ 1)
    (hz : ∀ x, T.observable (z • x) = u * T.observable x) :
    ∫ t, A.obs T t ∂unitCubeMeasure d = 0 := by
  have hv (t : Fin d → ℝ) : A.obs T (malcevMul A.c (A.coords z) t) = u * A.obs T t := by
    rw [obs,obs,A.point_mul hs,A.point_coords]
    exact hz (QuotientGroup.mk (A.point t))
  have h := integral_unitCubeMeasure_malcevMul_left (c:=A.c) (F:=A.obs T)
    A.triangular (A.periodic hs T) (A.continuous_obs T).aestronglyMeasurable (A.coords z)
  simp_rw [hv] at h
  rw [integral_const_mul] at h
  exact (mul_eq_zero.mp (show (u-1) * (∫ t, A.obs T t ∂unitCubeMeasure d) = 0 by
    rw [sub_mul,one_mul,h,sub_self])).resolve_left (sub_ne_zero.mpr hu)

end Frame
end BCHCoordinates

end
end AffineElliott
end
