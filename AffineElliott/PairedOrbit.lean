module

public import AffineElliott.CommonCenter
public import AffineElliott.GridInterpolation
public import Chowla.Forbidden.Aligned

/-! # Paired horizontal identities on the polynomial logarithm -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla Chowla.Direct Chowla.Terminal Chowla.StepDrop Chowla.Pair
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open scoped TensorProduct BigOperators NNReal
namespace FH

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d : ℕ} {G : Geometry s d} {T : Nil G}

open Subdirect VectorPolynomial PrimeTwist.Spectrum
variable {K : LieSubalgebra ℚ (Bool → G.L)} {p q j b : ℕ} {χ α β : G.L →ₗ[ℚ] ℚ}
    {g E B V : JointPath G}

theorem LiftAt.real (h : LiftAt K p q j χ α β) (u : ℝ ⊗[ℚ] G.L) :
    (q:ℝ)^j * realForm α u + (p:ℝ)^j * realForm β u = realForm χ u := by
  induction u using TensorProduct.inductionOn with
  | tmul r x =>
    simp only [realForm_tmul]
    have h' := congrArg (Rat.cast : ℚ → ℝ) (h.identity x)
    push_cast at h'
    linear_combination r * h'
  | add x y hx hy =>
    rw [map_add,map_add,map_add]
    linarith

theorem LiftAt.inside (h : LiftAt K p q j χ α β) (u : ℝ ⊗[ℚ] (Bool → G.L))
    (hu : u ∈ realificationLieSubalgebra K) :
    Forbidden.component false α u + Forbidden.component true β u = 0 := by
  obtain ⟨v,rfl⟩ := hu
  induction v using TensorProduct.inductionOn with
  | tmul r x =>
    change realForm α (r ⊗ₜ[ℚ] x.val false) + realForm β (r ⊗ₜ[ℚ] x.val true) = 0
    rw [realForm_tmul,realForm_tmul,← mul_add,← Rat.cast_add,h.kills x.val x.property,
      Rat.cast_zero,mul_zero]
  | add x y hx hy =>
    rw [map_add,map_add,map_add]
    linarith

theorem LiftAt.decompose (hs : 1 ≤ s) (h : LiftAt K p q j χ α β)
    (he : E*B*V = g) (hB : Inside (square G) K B)
    (ha : Aligned G g false b q T) (hb : Aligned G g true b p T) (t : ℝ) :
    Forbidden.orbit α T (q*t) + Forbidden.orbit β T (p*t) =
      (Forbidden.value false α E (t-b) + Forbidden.value false α V (t-b)) +
      (Forbidden.value true β E (t-b) + Forbidden.value true β V (t-b)) := by
  have h₀ : Forbidden.value false α B (t-b) + Forbidden.value true β B (t-b) = 0 :=
    h.inside _ (eval₂_mem_of_coefficients (realificationLieSubalgebra K).toSubmodule
      B.coord.val hB (fun _ : Unit => t-b))
  rw [← Forbidden.aligned_value ha,← Forbidden.aligned_value hb,← he,
    Forbidden.value_mul hs h.first,Forbidden.value_mul hs h.first,
    Forbidden.value_mul hs h.second,Forbidden.value_mul hs h.second]
  linarith

def coef (χ : G.L →ₗ[ℚ] ℚ) (T : Nil G) (n : ℕ) :=
  realForm χ (coefficients (traj G.model T).coord.val (Finsupp.single () n))

theorem orbit_as_sum (χ : G.L →ₗ[ℚ] ℚ) (T : Nil G) (t : ℝ) :
    Forbidden.orbit χ T t = coeffEval s (coef χ T) t := by
  have hd : DegreeLE wt s (traj G.model T).coord.val := T.orbit.degreeLE
  change realForm χ (eval₂ (fun _ : Unit => t) (traj G.model T).coord.val) = _
  conv_lhs => rw [OrbitNet.univariate_sum _ hd]
  rw [coeffEval,← Fin.sum_univ_eq_sum_range]
  simp only [map_sum,eval₂_monomial,map_smul,smul_eq_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [Finsupp.prod_single_index (by simp),mul_comm]
  rfl

def orbitMix (p q : ℕ) (α β : G.L →ₗ[ℚ] ℚ) (T : Nil G) (n : ℕ) :=
  (q:ℝ)^n * coef α T n + (p:ℝ)^n * coef β T n

theorem orbitMix_eval (p q : ℕ) (α β : G.L →ₗ[ℚ] ℚ) (T : Nil G) (t : ℝ) :
    coeffEval s (orbitMix p q α β T) t =
      Forbidden.orbit α T (q*t) + Forbidden.orbit β T (p*t) := by
  rw [orbit_as_sum,orbit_as_sum]
  simp only [orbitMix,coeffEval,← sum_add_distrib,mul_pow]
  exact sum_congr rfl fun n _ => by ring

end FH

end
end AffineElliott
end
