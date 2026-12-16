module

public import AffineElliott.FilteredAxis
public import Chowla.Horizontal.Factor

/-! # Horizontal characters on all coefficients of a product -/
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

open VectorPolynomial
variable {F : NilpotentLieFiltration L s}

theorem form_coeff_bch {χ : L →ₗ[ℚ] ℚ} (hc : Horizontal χ) (hs : 1 ≤ s)
    (u v : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)) (α : Unit →₀ ℕ) :
    realForm χ (coefficients (lieBCH s u v) α) =
    realForm χ (coefficients u α) + realForm χ (coefficients v α) := by
  let φ := (realForm χ).restrictScalars ℚ
  have he : VectorPolynomial.map φ (lieBCH s u v) =
      VectorPolynomial.map φ u + VectorPolynomial.map φ v := by
    apply sub_eq_zero.mp
    apply eq_zero_of_eval_zero
    intro x
    rw [map_sub,map_add,eval_map,eval_map,eval_map,eval_lieBCH,
      linearMap_lieBCH_eq_add φ (realForm_lie hc) hs,sub_self]
  have h := congrArg (fun z => coefficients z α) he
  simp only [coefficients_map,map_add,Finsupp.add_apply] at h
  exact h

theorem form_coeff_mul {χ : L →ₗ[ℚ] ℚ} (hc : Horizontal χ) (hs : 1 ≤ s)
    (u v : PolyGroup F.realification) (α : Unit →₀ ℕ) :
    realForm χ (coefficients (u*v).coord.val α) =
    realForm χ (coefficients u.coord.val α) + realForm χ (coefficients v.coord.val α) := by
  have he : (u*v).coord.val = lieBCH s u.coord.val v.coord.val :=
    map_lieBCH (F.realification.adaptedLieSubalgebra wt).incl s _ _
  rw [he,form_coeff_bch hc hs]

theorem middle_zero {χ : L →ₗ[ℚ] ℚ} (hc : Horizontal χ) (hs : 1 ≤ s)
    {u b v g : PolyGroup F.realification} (he : u*b*v = g)
    (h : ∀ α, realForm χ (coefficients g.coord.val α) =
      realForm χ (coefficients u.coord.val α) + realForm χ (coefficients v.coord.val α))
    (α : Unit →₀ ℕ) :
    realForm χ (coefficients b.coord.val α) = 0 := by
  have hv := h α
  rw [← he,form_coeff_mul hc hs,form_coeff_mul hc hs] at hv
  exact add_eq_left.mp (add_right_cancel hv)

end Slicing

end
end AffineElliott
end
