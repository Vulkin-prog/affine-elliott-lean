module

public import AffineElliott.AxisLine
public import AffineElliott.HorizontalPolynomial

/-! # An exact filtered factorization with a selectable residue -/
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
variable {g : D.filtration.realification.PolynomialOrbit wt}
namespace Axis
variable (A : Axis D w g H p)

def first (c : ℤ) (j : ℕ) := A.a j + (if j = 0 then (c:ℝ)/A.m else 0)
def lastInt (c : ℤ) (j : ℕ) := A.z j - (if j = 0 then c else 0)
def lastReal (c : ℤ) (j : ℕ) := (A.lastInt c j:ℝ) / A.m

theorem first_vanish (c : ℤ) (j : ℕ) (hj : w A.i < j) : A.first c j = 0 := by
  simp [first,(A.vanish j hj).1,show j ≠ 0 by omega]

theorem last_vanish (c : ℤ) (j : ℕ) (hj : w A.i < j) : A.lastReal c j = 0 := by
  simp [lastReal,lastInt,(A.vanish j hj).2,show j ≠ 0 by omega]

theorem together (c : ℤ) (j : ℕ) : A.first c j + A.lastReal c j = A.a j + (A.z j:ℝ) / A.m := by
  by_cases h : j = 0 <;> simp [first,lastReal,lastInt,h,sub_div]

def early (c : ℤ) := A.line (A.first c) (A.first_vanish c)
def late (c : ℤ) := A.line (A.lastReal c) (A.last_vanish c)
def middle (c : ℤ) := (A.early c)⁻¹ * D.filtration.realification.polynomialOrbitCoordinates
  Chowla.StepDrop.wt g * (A.late c)⁻¹

theorem combine (c : ℤ) : A.early c * A.middle c * A.late c =
    D.filtration.realification.polynomialOrbitCoordinates Chowla.StepDrop.wt g := by
  unfold middle
  group

theorem horizontal_zero (hs : 1 ≤ s) (c : ℤ) (α : Unit →₀ ℕ) :
    realForm A.χ (coefficients (A.middle c).coord.val α) = 0 := by
  refine middle_zero A.hor hs (A.combine c) (fun β => ?_) α
  rw [early,late,A.line_coeff,A.line_coeff,map_smul (realForm A.χ),map_smul (realForm A.χ),smul_eq_mul,smul_eq_mul,←add_mul,
    A.together]
  have h : realForm A.χ A.dir = (A.χ (D.basis A.i):ℝ) := by
    simp [dir,Basis.baseChange_apply,realForm_tmul]
  rw [h,mul_comm]
  have he := A.exact_form (β ())
  unfold term at he
  rw [unit_single] at he
  exact he

theorem grid (c : ℤ) :
    D.filtration.PolynomialRationalGrid D.basis Chowla.StepDrop.wt A.m (A.late c) := by
  have hm : (A.m:ℝ) ≠ 0 := by exact_mod_cast A.pos.ne'
  refine ⟨fun z => if A.i = z.2 then A.lastInt c (z.1 ()) else 0,?_⟩
  funext z
  change ((if A.i = z.2 then A.lastInt c (z.1 ()) else 0:ℤ):ℝ) = (A.m:ℝ) *
    (D.basis.baseChange ℝ).repr (coefficients (A.late c).coord.val z.1) z.2
  rw [late,A.line_coeff,A.dir_coeff]
  split <;> simp [lastReal,mul_div_cancel₀ _ hm]

theorem initial_cost (hD : D.GeometryComplexityLE p) (hp : 1 ≤ p)
    {c : ℤ} (hc : |(c:ℝ)| ≤ (A.m:ℝ)*D.grid) (j : ℕ) :
    |A.first c j| * H^j ≤ exp (2*p) := by
  have h₂ : 2*exp p ≤ exp (2*p) := by
    rw [two_mul p,exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp p]) (exp_pos p).le
  by_cases h : j = 0
  · subst j
    have hm : (0:ℝ) < A.m := Nat.cast_pos.mpr A.pos
    have h1 := A.small 0
    rw [pow_zero,mul_one] at h1
    have h2 : |(c:ℝ)/A.m| ≤ exp p := by
      rw [abs_div,abs_of_pos hm,div_le_iff₀ hm,mul_comm]
      exact hc.trans (mul_le_mul_of_nonneg_left hD.2.1 hm.le)
    rw [first,ite_eq_left rfl,pow_zero,mul_one]
    exact (abs_add_le ..).trans ((add_le_add h1 h2).trans (by linarith))
  · rw [first,ite_eq_right h,add_zero]
    exact (A.small j).trans (exp_le_exp.mpr (by linarith))

theorem slow (hD : D.GeometryComplexityLE p) (hp : 1 ≤ p) (hH : 0 < H)
    {c : ℤ} (hc : |(c:ℝ)| ≤ (A.m:ℝ)*D.grid) :
    D.filtration.PolynomialSlowBound D.basis Chowla.StepDrop.wt
      (fun _ => H) (exp (2*p)) (A.early c) := by
  intro α i
  rw [early,A.line_coeff,A.dir_coeff,unit_scale,le_div_iff₀ (by positivity)]
  split
  · exact A.initial_cost hD hp hc _
  · rw [abs_zero,zero_mul]
    exact (exp_pos _).le

end Axis
end Slicing

end
end AffineElliott
end
