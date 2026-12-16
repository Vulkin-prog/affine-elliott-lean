module

public import AffineElliott.SlowProduct

/-! # A single denominator for the two rational factors -/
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


theorem grid_product (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    (hD : D.GeometryComplexityLE p) (hp : 1 ≤ p) {q : ℕ} (hq : 0 < q) (hB : Height p 2 q)
    (x y : PolyGroup D.filtration.realification)
    (hx : D.filtration.PolynomialRationalGrid D.basis wt q x)
    (hy : D.filtration.PolynomialRationalGrid D.basis wt q y) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp ((outerDegree s d:ℝ)*p) ∧
      D.filtration.PolynomialRationalGrid D.basis wt m (x*y) := by
  let F := D.filtration
  let B := F.adaptedMonomialBasis D.basis w hw wt
  have ht : ∀ i, 0 < wt i := fun _ => Nat.zero_lt_one
  let : Fintype (AdaptedBasisIndex wt w) :=
    adaptedBasisIndexFintype wt w s ht (F.adaptedBasis_weight_le_step D.basis w hw)
  have hd : Fintype.card (AdaptedBasisIndex wt w) ≤ dimBound s d := by
    simpa only [dimBound,Fintype.card_fin,Fintype.card_unit] using
      adaptedBasisIndex_card_le wt w s ht (F.adaptedBasis_weight_le_step D.basis w hw)
  let lift := F.realAdaptedPolynomialGroupLift wt D.basis w hw
  have hcoord (u) (hu : F.PolynomialRationalGrid D.basis wt q u) :
      (B.baseChange ℝ).equivFun (lift u).coord ∈ realDenominatorGrid q := by
    apply (F.polynomialRationalGrid_groupHom_iff D.basis wt w hw q _).mp
    simp only [lift,F.realAdaptedPolynomialGroupHom_lift]
    exact hu
  have hc : ∀ i j k, RationalHeightLE (lieStructureConstants B i j k) ⌈exp p⌉₊ :=
    F.adaptedMonomialBasis_bracket_height D.basis w hw wt (one_le_ceil_exp p)
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
  obtain ⟨m,hm,hbound,hgrid⟩ := grid_cost B hp hd hc
    (F.adaptedPolynomialFiltration wt).lowerCentralSeries_eq_bot hq hB
  refine ⟨m,hm,hbound.mono (zero_le_one.trans hp) (le_max_right ..),?_⟩
  have he := (F.polynomialRationalGrid_groupHom_iff D.basis wt w hw m
    (lift x * lift y)).mpr (hgrid (lift x) (lift y) (hcoord _ hx) (hcoord _ hy))
  simp only [map_mul,lift,F.realAdaptedPolynomialGroupHom_lift] at he
  exact he

theorem outer_product (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    (hD : D.GeometryComplexityLE p) (hp : 1 ≤ p) (hH : 0 < H)
    {x y b z : PolyGroup D.filtration.realification}
    (hx : Outer D H p x b) (hy : Outer D H p y z) :
    Outer D H ((outerDegree s d:ℝ)*p) (x*y) (z*b) := by
  obtain ⟨hE,m,hm,hm',hb⟩ := hx
  obtain ⟨hF,n,hn,hn',hz⟩ := hy
  refine ⟨slow_product hw hD hp hH x y hE hF,?_⟩
  have hq : Height p 2 (m*n) :=
    Height.mul (a:=1) (b:=1) (by simpa [Height] using hm') (by simpa [Height] using hn')
  exact grid_product hw hD hp (Nat.mul_pos hm hn) hq z b
    (D.filtration.polynomialRationalGrid_of_dvd D.basis wt hn (dvd_mul_left _ _) _ hz)
    (D.filtration.polynomialRationalGrid_of_dvd D.basis wt hm (dvd_mul_right _ _) _ hb)

end Slicing

end
end AffineElliott
end
