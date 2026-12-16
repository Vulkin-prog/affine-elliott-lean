module

public import AffineElliott.MalcevQuotient
public import Chowla.Horizontal.Slow
public import Chowla.OrbitReduction.Integral

/-! # Every bounded-degree logarithm gives an adapted orbit on the cover -/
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

open Chowla.Horizontal
variable (P : Fin d → Polynomial ℝ)

def series (D : RationalFilteredNilmanifold L (step k d) d) (P : Fin d → Polynomial ℝ) :=
  polyLog k (fun j => (D.basis.baseChange ℝ).equivFun.symm (fun i => (P i).coeff j))

include h in
theorem adapted : D.filtration.realification.Adapted wt (series D P) := by
  rw [NilpotentLieFiltration.adapted_iff_coefficients]
  intro α
  rcases le_or_gt (Finsupp.weight wt α) k with ht|ht
  · change _ ∈ (D.filtration.realLayer _).toSubmodule
    rw [Chowla.OrbitReduction.real_layer _ _ _ h.layers]
    rw [Basis.mem_span_image]
    intro i _
    exact ht.trans (Nat.le_of_succ_le (weight_bounds k i).1)
  rw [series,degree_polyLog k _ α ht]
  exact Submodule.zero_mem _

def orbit := NilpotentLieFiltration.polynomialOrbitOfLog _ (h.adapted P)

theorem polynomial_at_integer {M : Type*} [LieRing M] [LieAlgebra ℚ M]
    (a : ℕ → M) (k : ℕ) (n : ℤ) :
    VectorPolynomial.eval (fun _ => (n:ℚ)) (polyLog k a) =
      ∑ i ∈ range (k+1), (n:ℚ)^i • a i := by
  rw [polyLog,map_sum]
  exact sum_congr rfl (fun i _ => by
    rw [VectorPolynomial.eval_monomial,Finsupp.prod_single_index (by simp)])

theorem orbit_log_integer (hP : ∀ i, (P i).natDegree ≤ k) (n : ℤ) :
    logarithm D (D.filtration.realification.polynomialOrbitEval wt (fun _ => n) (h.orbit P)) =
      fun i => (P i).eval (n:ℝ) := by
  change (D.basis.baseChange ℝ).equivFun (D.filtration.realification.polynomialOrbitEval wt (fun _ => n) (h.orbit P)).coord = _
  rw [NilpotentLieFiltration.polynomialOrbitEval_coord,orbit,
    NilpotentLieFiltration.polynomialOrbitOfLog_log,series,polynomial_at_integer,map_sum]
  funext i
  rw [Finset.sum_apply,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hP i))]
  refine sum_congr rfl fun j _ => ?_
  rw [←algebraMap_smul ℝ ((n:ℚ)^j),map_pow,map_intCast,map_smul,LinearEquiv.apply_symm_apply,
    Pi.smul_apply,smul_eq_mul,mul_comm]

theorem orbit_log (hP : ∀ i, (P i).natDegree ≤ k) (n : ℕ) :
    logarithm D (D.filtration.realification.polynomialOrbitEval wt (fun _ => n) (h.orbit P)) =
      fun i => (P i).eval (n:ℝ) := by
  simpa only [Int.cast_natCast] using h.orbit_log_integer P hP (n : ℤ)

end Standard
end Malcev

end
end AffineElliott
end
