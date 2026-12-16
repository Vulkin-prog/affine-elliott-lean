module

public import AffineElliott.FrameBias
public import AffineElliott.PowerBackSubstitution

/-! # The horizontal phase in shifted powers -/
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

open Chowla.StepDrop LastBlock AddCircle MeasureTheory
open scoped BigOperators
variable {p : ℝ} {q N : ℕ}
open Chowla.Subdirect PowerPhase VectorPolynomial

def powerRow (T : D.Niltest wt) (χ : L →ₗ[ℚ] ℚ) (q : ℕ) (j : Fin (s+1)) : CircleOne :=
  (((q:ℝ)^j.val * realForm χ (term T.orbit j.val) : ℝ) : CircleOne)

def tracePhase (T : D.Niltest wt) (q : ℕ) (k : Fin d → ℤ) (n : ℤ) : CircleOne :=
  ((∑ i, (k i:ℝ) * A.path T q n i : ℝ) : CircleOne)

theorem powerRow_eval (T : D.Niltest wt) (χ : L →ₗ[ℚ] ℚ) (q : ℕ) (n : ℤ) :
    phase (powerRow T χ q) n = ((realForm χ
      (evalAt T.orbit ((q:ℤ)*(n-1))).coord:ℝ) : CircleOne) := by
  rw [evalAt,NilpotentLieFiltration.polynomialOrbitEval_coord]
  conv_rhs => rw [Chowla.OrbitNet.univariate_sum T.orbit.log T.orbit.degreeLE]
  rw [map_sum,map_sum]
  have hc (f : Fin (s+1) → ℝ) : ((∑ i, f i:ℝ):CircleOne) = ∑ i, (f i:CircleOne) :=
    map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))) _ _
  rw [hc,phase]
  refine sum_congr rfl fun j _ => ?_
  rw [powerRow,←AddCircle.coe_zsmul,eval_monomial,Finsupp.prod_single_index (by simp),
    map_rat_smul,Rat.smul_def,Rat.cast_pow,Rat.cast_intCast]
  congr 1
  simp only [term,zsmul_eq_mul,Int.cast_pow,Int.cast_mul,Int.cast_natCast,mul_pow]
  ring

theorem phase_eq (T : D.Niltest wt) (q : ℕ) {k : Fin d → ℤ} (hk : IsCoordHorizChar A.c k) :
    phase (powerRow T (A.form k) q) = fun n => A.B • A.tracePhase T q k n := by
  funext n
  rw [powerRow_eval,A.form_coords hk,tracePhase,←AddCircle.coe_nsmul,nsmul_eq_mul]
  rfl

end Frame
end BCHCoordinates

end
end AffineElliott
end
