module

public import AffineElliott.JetCoordinates
public import AffineElliott.IntegrateFlow
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Identify the BCH polynomials by their logarithmic velocity -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace BCHCoordinates
open OAI.Erdos3 Module LieModule
open scoped TensorProduct
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

open QuotientGroup
variable [LieAlgebra ℝ L] {d : ℕ} (e : Basis (Fin d) ℝ L)

omit [LieAlgebra ℚ L] in
theorem poly_weak (W : Fin d → Polynomial ℝ) (t : ℝ) :
    Weak (fun a => e.equivFun.symm (fun i => (W i).eval (t+a)))
      (e.equivFun.symm (fun i => (W i).derivative.eval t)) := by
  intro φ
  simp only [Basis.equivFun_symm_apply,map_sum,map_smul,smul_eq_mul]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.mul_const ?_ _
  have h := (Polynomial.hasDerivAt (W i) (t+0)).comp (h:=fun a => t+a) 0
    ((hasDerivAt_id' 0).const_add t)
  simp only [add_zero,mul_one] at h
  exact h

/-- The two coordinate constructions of the group law agree. -/
theorem bch_eq (he : Triangular e) (hs : 2 ≤ s) (hn : lowerCentralSeries ℚ L L s = ⊥)
    (x y : L) :
    e.equivFun (lieBCH s x y) = bchCoord (constants e) (e.equivFun x) (e.equivFun y) := by
  let W := bchPoly (constants e) (e.equivFun x) (e.equivFun y)
  let f (t : ℝ) := e.equivFun.symm (fun i => (W i).eval t)
  let g (t : ℝ) := e.equivFun.symm (fun i => (W i).derivative.eval t)
  have hx : f 0 = x := by simp [f,W,bchPoly_eval_zero]
  have hv (t : ℝ) : variation s (f t) (g t) = y := by
    apply e.equivFun.injective
    funext i
    rw [variation_coords e he hs hn]
    simp only [f,g,LinearEquiv.apply_symm_apply]
    have hd := congrArg (fun p : Polynomial ℝ => p.eval t)
      (bchPoly_ode he (e.equivFun x) (e.equivFun y) i)
    rw [Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum] at hd
    rw [← hd]
    refine sum_congr rfl fun k _ => ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Algebra.algebraMap_self, RingHom.id_apply, eval_iterAdPoly]
    rfl
  have hp := integrate_left e hn f g x y hx (poly_weak e W) hv 1
  rw [one_smul] at hp
  rw [← hp]
  exact e.equivFun.apply_symm_apply _

theorem bch_assoc (he : Triangular e) (hs : 2 ≤ s) (hn : lowerCentralSeries ℚ L L s = ⊥)
    (x y z : Fin d → ℝ) :
    bchCoord (constants e) (bchCoord (constants e) x y) z =
      bchCoord (constants e) x (bchCoord (constants e) y z) := by
  obtain ⟨a,rfl⟩ := e.equivFun.surjective x
  obtain ⟨b,rfl⟩ := e.equivFun.surjective y
  obtain ⟨c,rfl⟩ := e.equivFun.surjective z
  simp only [← bch_eq e he hs hn,lieBCH_assoc hn]

end BCHCoordinates

end
end AffineElliott
end
