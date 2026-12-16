module

public import AffineElliott.ProductDenominator

/-! # Linear cost for multiplying slow factors in fixed dimension -/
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


def dimBound (s d : ℕ) := d * (s+1) * 2^s
def outerDegree (s d : ℕ) :=
  max (bchProductDegree s (dimBound s d) 1) (multDev s (dimBound s d))

theorem slow_product (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    (hD : D.GeometryComplexityLE p) (hp : 1 ≤ p) (hH : 0 < H)
    (x y : PolyGroup D.filtration.realification)
    (hx : D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (exp p) x)
    (hy : D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (exp p) y) :
    D.filtration.PolynomialSlowBound D.basis wt (fun _ => H)
      (exp ((outerDegree s d:ℝ)*p)) (x*y) := by
  let F := D.filtration
  let B := F.adaptedMonomialBasis D.basis w hw wt
  have ht : ∀ i, 0 < wt i := fun _ => Nat.zero_lt_one
  have hT : ∀ _ : Unit, 0 < H := fun _ => hH
  let E := F.scaledRealAdaptedMonomialBasis D.basis w hw wt (fun _ => H) hT
  let : Fintype (AdaptedBasisIndex wt w) :=
    adaptedBasisIndexFintype wt w s ht (F.adaptedBasis_weight_le_step D.basis w hw)
  have hd : Fintype.card (AdaptedBasisIndex wt w) ≤ dimBound s d := by
    simpa only [dimBound,Fintype.card_fin,Fintype.card_unit] using
      adaptedBasisIndex_card_le wt w s ht (F.adaptedBasis_weight_le_step D.basis w hw)
  let lift := F.realAdaptedPolynomialGroupLift wt D.basis w hw
  have hcoeff (u) (hu : F.PolynomialSlowBound D.basis wt (fun _ => H) (exp p) u) :
      ∀ i, |E.repr (lift u).coord i| ≤ exp (((1:ℕ):ℝ)*p) := by
    intro i
    rw [Nat.cast_one,one_mul]
    refine (F.scaledRealAdaptedMonomialBasis_bound_iff D.basis w hw wt (fun _ => H)
      hT _ i _).mpr ?_
    have h' : F.PolynomialSlowBound D.basis wt (fun _ => H) (exp p)
        (F.realAdaptedPolynomialGroupHom wt (lift u)) := by
      simp only [lift,F.realAdaptedPolynomialGroupHom_lift]
      exact hu
    exact (F.polynomialSlowBound_groupHom_iff D.basis wt w hw _ hT (exp_pos _).le _).mp h' i
  have he : F.realAdaptedPolynomialGroupHom wt (lift x * lift y) = x*y := by
    rw [map_mul];simp only [lift,F.realAdaptedPolynomialGroupHom_lift]
  rw [←he]
  apply (F.polynomialSlowBound_groupHom_iff D.basis wt w hw _ hT (exp_pos _).le _).mpr
  intro i
  apply (F.scaledRealAdaptedMonomialBasis_bound_iff D.basis w hw wt _ hT _ i _).mp
  have hc : ∀ i j k, RationalHeightLE (lieStructureConstants B i j k) ⌈exp p⌉₊ :=
    F.adaptedMonomialBasis_bracket_height D.basis w hw wt (one_le_ceil_exp p)
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
  have he' := bch_product_card hd E (lieStructureConstants B)
    (fun i j k => (F.scaledRealAdaptedMonomialBasis_structure D.basis w hw wt _ hT i j k).symm)
    hc (F.adaptedPolynomialFiltration wt).realification.lowerCentralSeries_eq_bot
    hp (lift x) (lift y) (hcoeff x hx) (hcoeff y hy) i
  exact he'.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left ..)) (zero_le_one.trans hp)))

end Slicing

end
end AffineElliott
end
