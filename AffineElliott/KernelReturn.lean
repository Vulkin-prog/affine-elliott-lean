module

public import AffineElliott.PushSplit
public import AffineElliott.KernelSampling

/-! # Lift a factorization from the kernel with a linear logarithmic cost -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Slicing
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open Chowla.StepDrop Chowla.Subdirect BCHCoordinates.Frame LastBlock PowerPhase
open scoped TensorProduct BigOperators
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d} {w : Fin d → ℕ} {H p : ℝ}
variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {T : D.Niltest wt}

namespace Axis.Model
open NilpotentLieBCHGroup
variable {A : Axis D w T.orbit H p} (M : A.Model)

variable [TopologicalSpace (ℝ ⊗[ℚ] A.K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] A.K)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] A.K)] [T2Space (ℝ ⊗[ℚ] A.K)]

def liftRate (s d : ℕ) : ℝ := (1+(outerDegree s d:ℝ))*(pushDegree d:ℝ)

theorem liftRate_one (s d : ℕ) : 1 ≤ liftRate s d := by
  exact one_le_mul_of_one_le_of_one_le (by simp) ((by norm_num : (1:ℝ) ≤ 3).trans (push_three d))

theorem rebuild {r : ℝ} (hs : 2 ≤ s) (hp : 1 ≤ p) (hH : 0 < H) (hT : T.ComplexityLE p)
    (hr : 9*p ≤ r) {a : ℕ} {S : M.E.Niltest wt} (hS : M.Realizes a S)
    (hc : Conclusion M.E S H r) : Conclusion D T H (liftRate s d*r) := by
  obtain ⟨J,hJ,hz,hg⟩ := hc
  have hφ : MatrixBound M.E D A.K.incl.toLinearMap r :=
    fun i j => (M.common.height i j).trans (by linarith)
  have he := M.common.dim.le
  have hed : (finrank ℚ A.K:ℝ) ≤ r :=
    (Nat.cast_le.mpr he).trans (hT.1.1.trans (by linarith))
  have heq : traj M.E S = M.inner (A.residue a) := by
    rw [traj,hS.1,orbit,MulEquiv.apply_symm_apply]
  rw [heq] at hg
  have hi := image_split A.K.incl M.incl (by linarith) hH hed he hφ hg
  rw [M.push_inner (by omega)] at hi
  let R := (pushDegree d:ℝ)*r
  have hR : 3*r ≤ R := mul_le_mul_of_nonneg_right (push_three d) (by linarith)
  have ho : Outer D H (2*p) (A.early (A.residue a)) (A.late (A.residue a)) :=
    ⟨A.slow hT.1 hp hH (A.residue_bound a),A.m,A.pos,
      A.price.trans (exp_le_exp.mpr (by linarith)),A.grid _⟩
  have hh := surrounding A.layers (hT.1.mono D (show p ≤ R by linarith)) (by linarith)
    hH (ho.mono D hH (by linarith)) hi
  rw [A.combine] at hh
  have hk := small_map A.K.incl (by linarith) he hφ hJ
  have hout : liftRate s d*r = R + (outerDegree s d:ℝ)*R := by unfold liftRate R; ring
  rw [hout]
  have hpos : 0 ≤ R := by linarith
  exact ⟨J.map A.K.incl,hk.mono D (le_add_of_nonneg_right (by positivity)),M.avoid hS hz,
    hh.mono D hH (le_add_of_nonneg_left hpos)⟩

end Axis.Model
end Slicing

end
end AffineElliott
end
