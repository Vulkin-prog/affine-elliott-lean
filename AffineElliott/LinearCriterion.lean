module

public import AffineElliott.ProductLip

/-! # The fixed-dimensional subgroup criterion and exact product test -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Direct Chowla.Terminal Chowla.StepDrop Chowla.Pair
open Chowla.Levels Chowla.MarkedGraph
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open scoped TensorProduct NNReal BigOperators
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff
variable {s d : ℕ} {p r : ℝ} {G : Geometry s d}

/-- A progression with no shift is enough for comparing two blocks. -/
def LinearCriterion (s d : ℕ) (C : ℝ) : Prop :=
  ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ),
    (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
    ∀ (T : D.Niltest wt) (q n : ℕ) (p H : ℝ),
    1 ≤ p → T.ComplexityLE p → Real.exp (C*p) ≤ H →
    0 < q → (q:ℝ) ≤ Real.exp p →
    Real.exp (-p)*H ≤ n → (n:ℝ) ≤ Real.exp p*H → Bias D T 0 q n p →
    Conclusion D T H (C*p)

theorem paired_product {d : ℕ} (G : Geometry s d) {r : ℝ} (A D : Nil G) (hr : 2 ≤ r)
    (hA : A.ComplexityLE r) (hD : D.ComplexityLE r) (hA' : A.normBound ≤ 1)
    (hD' : D.normBound ≤ 1) :
  ∃ (T : Nil (doubled G)) (view : Bool → (square G).Space → G.model.Space),
    T.ComplexityLE (6*r) ∧
    (∀ i z x, view i (z • x) = see G i z • view i x) ∧
    (∀ x, T.observable x = A.observable (view false x) * star (D.observable (view true x))) ∧
    (∀ x, T.eval x = A.eval x * star (D.eval x)) ∧
    (∀ i, VectorPolynomial.map
      ((realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i)).toLinearMap.restrictScalars ℚ)
      T.orbit.log = (if i then D.orbit else A.orbit).log) := by
  obtain ⟨U,_,hU,horb,hev,hobs⟩ := Joint.exists_cross G hr A D hA hD hA' hD'
  obtain ⟨T,hT,hTo,hTobs,hTe⟩ := shrink_product (A:=A) (B:=D) U hr hA hD hA' hD' hU hobs
  refine ⟨T,Joint.view (fun _ : Bool => G),hT,?_,fun z => (congrFun hTobs z).trans (hobs z),
    fun x => (hTe x).trans (hev x),?_⟩
  · exact productProjection_smul (fun _ : Bool => G.model)
  · intro i
    rw [hTo,horb]
    exact NilpotentLieFiltration.piRealOrbit_project_log (fun _ : Bool => G.model.filtration)
      (fun j => if j then D.orbit else A.orbit) i

end LastBlock

end
end AffineElliott
end
