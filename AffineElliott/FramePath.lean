module

public import AffineElliott.FrameAction
public import Chowla.StepDrop.Affine
public import Chowla.OrbitNet.Coefficient
public import Chowla.OrbitReduction.Integral

/-! # Polynomial paths in both systems of coordinates -/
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

open Chowla.StepDrop VectorPolynomial
open scoped Pointwise
variable (g : D.filtration.realification.PolynomialOrbit wt)

theorem layers_e (k : ℕ) :
    D.filtration.layer k = Submodule.span ℚ (A.e '' {i | k ≤ A.deg i}) := by
  have h : A.e '' {i | k ≤ A.deg i} = (A.B:ℚ) • (A.b '' {i | k ≤ A.deg i}) := by
    change _ = (fun x : L => (A.B:ℚ) • x) '' (A.b '' {i | k ≤ A.deg i})
    rw [Set.image_image]
    exact congrArg (fun f => f '' {i | k ≤ A.deg i}) (funext A.e_apply)
  rw [h,Submodule.span_smul_eq_of_isUnit _ _ (isUnit_iff_ne_zero.mpr
    (by exact_mod_cast A.pos.ne' : (A.B:ℚ) ≠ 0)),A.layers]
  exact (basis_reindex_span_weights D.basis A.perm w k).symm

theorem layer_zero (k : ℕ) (i : Fin d) (h : A.deg i < k)
    (x : ℝ ⊗[ℚ] L) (hx : x ∈ D.filtration.realification.layer k) : A.E.repr x i = 0 := by
  change x ∈ (D.filtration.realLayer k).toSubmodule at hx
  rw [Chowla.OrbitReduction.real_layer _ _ _ A.layers_e,(A.e.baseChange ℝ).mem_span_image] at hx
  by_contra hn
  exact (not_le_of_gt h) (hx (Finsupp.mem_support_iff.mpr hn))

def term (j : ℕ) := coefficients g.log (Finsupp.single () j)

theorem term_mem (j : ℕ) : term g j ∈ D.filtration.realification.layer j := by
  have h := (D.filtration.realification.adapted_iff_coefficients wt g.log).mp
    g.adapted (Finsupp.single () j)
  simpa only [Finsupp.weight_single,wt,smul_eq_mul,mul_one,term] using h

def axisPoly (i : Fin d) : Polynomial ℝ :=
  ∑ j : Fin (s+1), Polynomial.C (A.E.repr (term g j.val) i) * Polynomial.X ^ j.val

theorem axisPoly_deg : HasWeightedDeg A.deg 0 (A.axisPoly g) := by
  intro i
  refine ⟨by omega,?_⟩
  rw [Nat.sub_zero]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  rcases le_or_gt j.val (A.deg i) with hj | hj
  · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hj
  · rw [A.layer_zero _ i hj _ (term_mem g _)]
    simp

def evalAt (n : ℤ) : D.RealGroup :=
  D.filtration.realification.polynomialOrbitEval wt (fun _ => n) g

theorem axisPoly_eval (n : ℤ) (i : Fin d) :
    A.E.equivFun (evalAt g n).coord i = (A.axisPoly g i).eval (n:ℝ) := by
  rw [evalAt,NilpotentLieFiltration.polynomialOrbitEval_coord]
  conv_lhs => rw [Chowla.OrbitNet.univariate_sum g.log g.degreeLE]
  rw [Basis.equivFun_apply,axisPoly,←Polynomial.coe_evalRingHom]
  simp only [map_sum,Finsupp.finsetSum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_monomial,Finsupp.prod_single_index (by simp),map_rat_smul,Finsupp.smul_apply,
    Rat.smul_def,Rat.cast_pow,Rat.cast_intCast,Polynomial.coe_evalRingHom,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,mul_comm]
  rfl

theorem polySeq :
    IsCoordPolySeq A.deg A.c (fun n => A.coords (evalAt g n)) :=
  IsCoordPolySeq.expToMalcev A.triangular A.graded
    (g:=fun n => A.E.equivFun (evalAt g n).coord)
    ⟨A.axisPoly g,A.axisPoly_deg g,fun n => funext (A.axisPoly_eval g n)⟩

end Frame
end BCHCoordinates

end
end AffineElliott
end
