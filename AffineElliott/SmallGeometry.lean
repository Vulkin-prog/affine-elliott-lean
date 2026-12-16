module

public import AffineElliott.StrongMode
public import Chowla.MarkedGraph.Branches

/-! # Commutativity in step one or in dimension at most two -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla
open Chowla.Terminal
open Chowla.Direct (Geometry)
open Chowla.MarkedGraph (Supported UnitTest)
open Chowla.Levels (Word)
open Chowla.Vertical
open OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
open OAI.Erdos3
open scoped TensorProduct
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff
variable {s d m r : ℕ} {G : Geometry s d} {D : Scene} {p q : ℝ}

theorem three_directions {x y z : G.L} (h : ⁅x,y⁆ ≠ 0) (hz : z ≠ 0)
    (hc : ∀ a : G.L, ⁅a,z⁆ = 0) : LinearIndependent ℚ ![x,y,z] := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  rw [Fin.sum_univ_three] at hf
  change f 0 • x + f 1 • y + f 2 • z = 0 at hf
  have h₁ : f 1 = 0 := by
    have he := congrArg (fun w : G.L => ⁅x,w⁆) hf
    simp only [lie_add,lie_smul,lie_self,smul_zero,zero_add,hc,add_zero,lie_zero] at he
    exact (smul_eq_zero.mp he).resolve_right h
  have h₀ : f 0 = 0 := by
    have he := congrArg (fun w : G.L => ⁅y,w⁆) hf
    simp only [lie_add,lie_smul,lie_self,smul_zero,hc,add_zero,lie_zero] at he
    exact (smul_eq_zero.mp he).resolve_right (by rw [← lie_skew]; exact neg_ne_zero.mpr h)
  have h₂ : f 2 = 0 := by
    rw [h₀,h₁,zero_smul,zero_smul,zero_add,zero_add] at hf
    exact (smul_eq_zero.mp hf).resolve_right hz
  fin_cases i <;> assumption

theorem three_of_noncommuting (hn : ¬∀ x y : G.L, ⁅x,y⁆ = 0) : 3 ≤ d := by
  push Not at hn
  obtain ⟨x,y,h⟩ := hn
  let : Nontrivial G.L := ⟨_,_,h⟩
  let : LieRing.IsNilpotent G.L :=
    LieModule.IsNilpotent.mk G.L G.model.filtration.lowerCentralSeries_eq_bot
  let : Nontrivial (LieAlgebra.center ℚ G.L) := LieAlgebra.non_trivial_center_of_isNilpotent
  obtain ⟨z,hz⟩ := exists_ne (0 : LieAlgebra.center ℚ G.L)
  have h₀ : (z:G.L) ≠ 0 := fun he => hz (Subtype.ext he)
  have hc : ∀ a : G.L, ⁅a,(z:G.L)⁆ = 0 := z.property
  let : Module.Finite ℚ G.L := Module.Finite.of_basis G.model.basis
  have hh := (three_directions (G:=G) h h₀ hc).fintype_card_le_finrank
  simpa [Module.finrank_eq_card_basis G.model.basis] using hh

theorem low_geometry (h : s ≤ 1 ∨ d ≤ 2) (G : Geometry s d) :
    ∀ x y : G.L, ⁅x,y⁆ = 0 := by
  by_contra hn
  have := step_two_of_nonabelian (G:=G) hn
  have := three_of_noncommuting (G:=G) hn
  omega

end LastBlock

end
end AffineElliott
end
