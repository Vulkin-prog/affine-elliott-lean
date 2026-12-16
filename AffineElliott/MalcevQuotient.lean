module

public import AffineElliott.MalcevCover

/-! # Pull a periodic Mal'cev observable back to a rational cover -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Malcev
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open BCHCoordinates QuotientGroup LastBlock
open scoped TensorProduct BigOperators
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d k : ℕ}
  {e : Basis (Fin d) ℚ L} {p : ℝ}

variable {D : RationalFilteredNilmanifold L (step k d) d}
  {F : (Fin d → ℝ) → ℂ}

namespace Standard
variable (h : Standard D)

def logarithm (D : RationalFilteredNilmanifold L (step k d) d) (x : D.RealGroup) :=
  (D.basis.baseChange ℝ).equivFun x.coord

def coords (D : RationalFilteredNilmanifold L (step k d) d) (x : D.RealGroup) :=
  expToMalcev (coeff D.basis) (logarithm D x)

def descend (D : RationalFilteredNilmanifold L (step k d) d)
    (F : (Fin d → ℝ) → ℂ) (x : D.Space) : ℂ :=
  F (coords D (Quotient.out x))

include h

theorem mul (x y : D.RealGroup) :
    coords D (x*y) = malcevMul (coeff D.basis) (coords D x) (coords D y) := by
  have ht : Triangular (D.basis.baseChange ℝ) := by
    unfold Triangular
    rw [base_constants]
    exact h.flag.strict
  have he : logarithm D (x*y) = bchCoord (coeff D.basis) (logarithm D x) (logarithm D y) := by
    rw [←base_constants]
    exact bch_eq _ ht (step_two k d) D.filtration.realification.lowerCentralSeries_eq_bot
      x.coord y.coord
  unfold coords malcevMul
  rw [malcevToExp_expToMalcev h.flag.strict,malcevToExp_expToMalcev h.flag.strict,he]

theorem integer {y : D.RealGroup} (hy : y ∈ D.realLattice) : IntegralVec (coords D y) := by
  obtain ⟨z,hz,rfl⟩ := hy
  have hg := (bchSubgroupCoordinates_repr D.basis D.lattice z).mpr hz
  rw [h.grid] at hg
  obtain ⟨u,hu⟩ := hg
  have hx : logarithm D (NilpotentLieBCHGroup.realificationHom z) =
      fun i => algebraMap ℝ ℝ (D.grid:ℝ) * (u i:ℝ) := by
    funext i
    change (D.basis.baseChange ℝ).repr (rationalLieInclusion z.coord) i = _
    rw [rationalLieInclusion_coordinates,←Basis.equivFun_apply,hu]
    simp
  have h' := ClosedGrid.fromExp h.closed (x:=fun i => (u i:ℝ)) (fun i => ⟨u i,rfl⟩)
  intro i
  obtain ⟨n,hn⟩ := h' i
  refine ⟨(D.grid:ℤ)*n,?_⟩
  rw [coords,hx,expToMalcev_smul_scale h.flag.strict,hn]
  simp

theorem read (hp : IsRightIntPeriodic (coeff D.basis) F) (x : D.RealGroup) :
    descend D F (QuotientGroup.mk x) = F (coords D x) := by
  let y : D.RealGroup := Quotient.out (QuotientGroup.mk x : D.Space)
  have hy : (QuotientGroup.mk y : D.Space) = QuotientGroup.mk x := Quotient.out_eq _
  have hz := h.integer (QuotientGroup.eq.mp hy.symm)
  choose a ha using hz
  have he : coords D (x⁻¹*y) = fun i => (a i:ℝ) := funext ha
  have hc := h.mul x (x⁻¹*y)
  rw [mul_inv_cancel_left,he] at hc
  change F (coords D y) = _
  rw [hc,hp]

end Standard
end Malcev

end
end AffineElliott
end
