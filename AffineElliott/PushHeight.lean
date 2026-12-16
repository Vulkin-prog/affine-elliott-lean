module

public import AffineElliott.RationalProduct
public import Chowla.StepDrop.Lift
public import Chowla.StepDrop.Small

/-! # Fixed-dimensional denominators and heights under a linear map -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Slicing
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup Module LastBlock
open scoped TensorProduct
variable {s d a u n : ℕ} {p : ℝ} {ι : Type*} [Fintype ι]

open Chowla.StepDrop OAI.Erdos3.NilpotentLieFiltration
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]
  {D : RationalFilteredNilmanifold L s d} {w : Fin d → ℕ} {H : ℝ}


open VectorPolynomial
variable {K : Type*} [LieRing K] [LieAlgebra ℚ K] {e : ℕ}
    {E : RationalFilteredNilmanifold K s e}

def pushDegree (d : ℕ) := 3 + (d*d*2+1) + coordinateDegree d 2 2

theorem push_three (d : ℕ) : 3 ≤ (pushDegree d:ℝ) := by
  exact_mod_cast (show 3 ≤ pushDegree d by unfold pushDegree;omega)

theorem transport_den (A : K →ₗ[ℚ] L) (hA : Filtered E.filtration D.filtration A)
    (g : PolyGroup E.filtration.realification) (hp : 1 ≤ p) (he : e ≤ d)
    (h : MatrixBound E D A p) {m : ℕ} (hm : 0 < m) (hm' : (m:ℝ) ≤ exp p)
    (hg : E.filtration.PolynomialRationalGrid E.basis wt m g) :
    ∃ m' : ℕ, 0 < m' ∧ (m':ℝ) ≤ exp ((pushDegree d:ℝ)*p) ∧
      D.filtration.PolynomialRationalGrid D.basis wt m'
        (transport E.filtration D.filtration A hA g) := by
  let B := LinearMap.toMatrix E.basis D.basis A
  refine ⟨matrixDenominator B * m,Nat.mul_pos (matrixDenominator_pos B) hm,?_,?_⟩
  · have hB (i j) : RationalHeightLE (B i j) ⌈exp p⌉₊ := by
      rw [show B i j = D.basis.repr (A (E.basis j)) i from LinearMap.toMatrix_apply _ _ _ _ _]
      exact rationalHeightLE_ceil_exp (h j i)
    have hdim : Fintype.card (Fin d) * Fintype.card (Fin e) ≤ d*d := by rw [Fintype.card_fin,Fintype.card_fin];exact Nat.mul_le_mul_left _ he
    have hp' := zero_le_one.trans hp
    have hden := ((Height.ceil hp).pow hp' hdim).shrink (matrixDenominator_le B hB)
    have hM : Height p 1 m := by simpa [Height] using hm'
    exact (hden.mul hM).mono hp' (by unfold pushDegree;omega)
  · obtain ⟨z,hz⟩ := hg
    have hgrid (α : Unit →₀ ℕ) :
        (D.basis.baseChange ℝ).equivFun
          (coefficients ((transport E.filtration D.filtration A hA g).coord :
            VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)) α) ∈ realDenominatorGrid (matrixDenominator B*m) := by
      rw [transport_coeff,real_matrix E D A]
      exact real_matrix_denominator_grid B m _ ⟨fun i => z (α,i), funext fun i => congrFun hz (α,i)⟩
    choose v hv using hgrid
    exact ⟨fun t => v t.1 t.2,funext fun t => congrFun (hv t.1) t.2⟩


theorem small_map (φ : K →ₗ⁅ℚ⁆ L) (hp : 1 ≤ p) (he : e ≤ d)
    (h : MatrixBound E D φ.toLinearMap p) {J : LieSubalgebra ℚ K} (hJ : Small E J p) :
    Small D (J.map φ) ((pushDegree d:ℝ)*p) := by
  obtain ⟨v,hspan,hv⟩ := hJ
  have hs : Submodule.span ℚ (Set.range (φ.toLinearMap ∘ v)) = (J.map φ).toSubmodule := by
    rw [Set.range_comp,←Submodule.map_span,hspan]
    rfl
  apply Small.of_spanning D (by positivity) _ _ hs
  intro i j
  have hc := linearMap_coordinate_height E.basis D.basis φ.toLinearMap
    (fun r t => rationalHeightLE_ceil_exp (h r t)) (v i)
    (fun r => rationalHeightLE_ceil_exp (hv i r)) j
  have hdim : Fintype.card (Fin e) ≤ d := by simpa using he
  exact rationalLogHeight_le_of_height hc
    (((Height.ceil hp).coord (Height.ceil hp) hp hdim).mono
      (zero_le_one.trans hp) (by unfold pushDegree;omega))

end Slicing

end
end AffineElliott
end
