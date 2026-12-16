module

public import AffineElliott.AxisSplit
public import Chowla.Horizontal.Period

/-! # Remove the right factor exactly on a residue class -/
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

open Chowla.PrimeTwist.Spectrum NilpotentLieBCHGroup

def period := D.grid * A.m
theorem period_pos : 0 < A.period := Nat.mul_pos D.grid_pos A.pos

def residue (n : ℕ) : ℤ := Chowla.Horizontal.intVal s A.z (n % A.period) % (A.period:ℤ)

theorem residue_bound (n : ℕ) : |(A.residue n:ℝ)| ≤ (A.m:ℝ)*D.grid := by
  have h : (0:ℤ) < A.period := by exact_mod_cast A.period_pos
  have h₁ : (0:ℝ) ≤ A.residue n := by
    exact_mod_cast Int.emod_nonneg (Chowla.Horizontal.intVal s A.z (n % A.period)) h.ne'
  have h₂ : (A.residue n:ℝ) < A.period := by
    exact_mod_cast Int.emod_lt_of_pos (Chowla.Horizontal.intVal s A.z (n % A.period)) h
  rw [abs_of_nonneg h₁,mul_comm,← Nat.cast_mul]
  exact h₂.le

theorem period_bound (hD : D.GeometryComplexityLE p) : (A.period:ℝ) ≤ exp (2*p) := by
  rw [period,Nat.cast_mul,two_mul p,exp_add]
  exact mul_le_mul hD.2.1 A.price (Nat.cast_nonneg _) (exp_pos _).le

theorem value_late (c : ℤ) (n : ℕ) :
    value s (A.lastReal c) n = rightEval s A.z n / A.m - (c:ℝ) / A.m := by
  simp only [value,lastReal,lastInt,Int.cast_sub,Int.cast_ite,Int.cast_zero,
    sub_div,mul_sub,sum_sub_distrib,rightEval,coeffEval]
  congr 1
  · rw [Finset.sum_div]
    exact sum_congr rfl fun j _ => by rw [mul_div_assoc',mul_comm]
  · rw [sum_eq_single 0] <;> simp_all

theorem late_period (a t : ℕ) :
    Chowla.Freeze.valAt D (a + A.period*t) (A.late (A.residue a)) ∈ D.realLattice := by
  have hmod : (a + A.period*t) % (D.grid*A.m) = a % A.period := by
    rw [period,Nat.add_mul_mod_self_left]
  obtain ⟨b,hb⟩ := Chowla.Horizontal.rep_diff s A.z A.pos hmod
  change (A.residue a:ℝ) / A.m - rightEval s A.z (↑(a+A.period*t:ℕ)) / A.m = (D.grid:ℝ)*b at hb
  rw [late,A.line_value,A.value_late,← neg_sub, hb]
  have hu : (fun i => D.basis.repr (D.basis A.i) i) ∈ denominatorGrid 1 := by
    refine ⟨fun i => if A.i = i then 1 else 0,?_⟩
    intro i
    simp [Finsupp.single_apply]
  have h := Chowla.Horizontal.line_mem D hu (-b)
  rw [Nat.mul_one,Int.cast_neg,mul_neg] at h
  unfold dir
  rw [Basis.baseChange_apply]
  exact h

theorem dir_length : coordinateL2Norm ((D.basis.baseChange ℝ).equivFun A.dir) = 1 := by
  simp only [dir,coordinateL2Norm,Basis.equivFun_self]
  simp [ite_pow]

theorem eval_split (a t : ℕ) :
    let n := a + A.period*t
    let c := A.residue a
    (QuotientGroup.mk (evalAt g n) : D.Space) =
      (realBCHLine A.dir (value s (A.first c) n) : D.RealGroup) •
        (QuotientGroup.mk (Chowla.Freeze.valAt D n (A.middle c)) : D.Space) := by
  intro n c
  have he : evalAt g n = Chowla.Freeze.valAt D n (A.early c * A.middle c * A.late c) := by
    rw [A.combine]; rfl
  rw [he,map_mul,QuotientGroup.mk_mul_of_mem _ (A.late_period a t),map_mul,early,A.line_value]
  rfl

end Axis
end Slicing

end
end AffineElliott
end
