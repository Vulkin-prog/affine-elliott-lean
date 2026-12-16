module

public import AffineElliott.AxisModel
public import AffineElliott.FreezeAxis

/-! # A translated test on the smaller-dimensional model -/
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

abbrev phi : M.E.RealGroup →* D.RealGroup :=
  realificationMap (hnil := M.E.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot) A.K.incl

def orbit (a : ℕ) :=
  (M.E.filtration.realification.polynomialOrbitCoordinates wt).symm (M.inner (A.residue a))

theorem orbit_value (hs : 1 ≤ s) (a j : ℕ) :
    M.phi (evalAt (M.orbit a) j) =
      Chowla.Freeze.valAt D j (A.middle (A.residue a)) := by
  have h := push_eval _ _ A.K.incl M.incl (M.inner (A.residue a)) (fun _ => (j:ℤ))
  rw [M.push_inner hs] at h
  exact h.symm

variable [TopologicalSpace (ℝ ⊗[ℚ] A.K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] A.K)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] A.K)] [T2Space (ℝ ⊗[ℚ] A.K)]

def Realizes (a : ℕ) (S : M.E.Niltest wt) : Prop :=
  S.orbit = M.orbit a ∧ ∀ x : M.E.RealGroup, S.observable (QuotientGroup.mk x) =
    T.observable (QuotientGroup.mk (A.frozen a * M.phi x))

theorem sample_eval (hs : 1 ≤ s) {a : ℕ} {S : M.E.Niltest wt} (hS : M.Realizes a S)
    (j : ℕ) :
    S.eval (fun _ => (a:ℤ) + (A.period:ℤ)*j) = A.frozenEval a j := by
  rw [← Nat.cast_mul,← Nat.cast_add,Niltest.eval,hS.1,hS.2]
  have he := M.orbit_value hs a (a+A.period*j)
  unfold evalAt at he
  rw [he]
  rfl

theorem avoid {a : ℕ} {S : M.E.Niltest wt} (hS : M.Realizes a S)
    {K' : LieSubalgebra ℚ A.K} (hk : Avoids M.E S K') :
    Avoids D T (K'.map A.K.incl) := by
  intro z hz hcent u hu
  rw [realificationLieSubalgebra_map] at hz
  obtain ⟨y,hy,hyz⟩ := hz
  let b : M.E.RealGroup := ⟨y⟩
  have hφ : M.phi b = z := NilpotentLieBCHGroup.ext hyz
  have hinj : Function.Injective M.phi := fun _ _ he =>
    NilpotentLieBCHGroup.ext (realificationLieHom_incl_injective A.K
      (congrArg (fun x : D.RealGroup => x.coord) he))
  refine hk b hy (fun x => ?_) u ?_
  · change b*x = x*b
    apply hinj
    rw [map_mul,map_mul,hφ,(hcent _).eq]
  intro x
  obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective x
  change S.observable (QuotientGroup.mk (b*v)) = _
  rw [hS.2,hS.2,map_mul,hφ,←mul_assoc,(hcent (A.frozen a)).eq.symm,mul_assoc]
  exact hu (QuotientGroup.mk (A.frozen a * M.phi v))

def sampleCost (s d : ℕ) := (1 + observableLoss s d) * selectCost s

theorem sample_ge (s d : ℕ) : selectCost s ≤ sampleCost s d :=
  le_mul_of_one_le_left (by linarith [select_ge s]) (le_add_of_nonneg_right (observable_pos s d).le)

theorem sample (hp : 1 ≤ p) (hT : T.ComplexityLE p) (hH : 0 < H)
    {a : ℕ} (ha : (a:ℝ) ≤ exp p * H) :
    ∃ S : M.E.Niltest wt, S.ComplexityLE (sampleCost s d*p) ∧ M.Realizes a S := by
  let r := selectCost s*p
  have hp' : 0 ≤ p := zero_le_one.trans hp
  have hpr : p ≤ r := le_mul_of_one_le_left hp' (by linarith [select_ge s])
  have hr := hp.trans hpr
  have he : M.E.GeometryComplexityLE (kernelLoss d*r) :=
    M.common.geometry.mono _ (mul_le_mul_of_nonneg_left hpr (by unfold kernelLoss; positivity))
  have hh (i j) : rationalLogHeight (D.basis.repr (A.K.incl (M.E.basis i)) j) ≤
      4*(r+1)+1 := (M.common.height i j).trans (by linarith)
  have hg (i) : |(D.basis.baseChange ℝ).repr (A.frozen a).coord i| ≤ exp (6*(r+1)) := by
    apply (A.frozen_bound hp hH hT ha i).trans (exp_le_exp.mpr ?_)
    unfold r selectCost at *
    linarith
  obtain ⟨S,hS,_,hv,ho⟩ := fixed_pull_observable (D:=D) (E:=M.E) A.K.incl hr
    M.common.lattice he M.common.dim.le hh T (hT.mono hpr) (A.frozen a) hg (M.orbit a)
  refine ⟨S,hS.mono ?_,hv,ho⟩
  rw [sampleCost,mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (hp'.trans hpr)

end Axis.Model
end Slicing

end
end AffineElliott
end
