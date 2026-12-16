module

public import AffineElliott.FilteredAxis
public import Chowla.Horizontal.Factor
public import Chowla.StepDrop.LinCoeff
public import Chowla.Freeze.Basic
public import OAI.Combinatorics.Progressions.Nilpotent.BCHUniformQuotientCharts

/-! # Filtered lines through the last active coordinate -/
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

def dir := (D.basis.baseChange ℝ) A.i

theorem degree : w A.i ≤ s := degree_le D w A.layers A.i

theorem dir_mem (j : ℕ) (h : j ≤ w A.i) (r : ℝ) :
    r • A.dir ∈ D.filtration.realification.layer j := by
  change r • A.dir ∈ (D.filtration.realLayer j).toSubmodule
  rw [Chowla.OrbitReduction.real_layer _ _ _ A.layers]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A.i,h,rfl⟩)

def scalarLog (f : ℕ → ℝ) :=
  Chowla.Horizontal.polyLog s (fun j => f j • A.dir)

theorem scalar_coeff (f : ℕ → ℝ) (hf : ∀ j, w A.i < j → f j = 0) (α : Unit →₀ ℕ) :
    coefficients (A.scalarLog f) α = f (α ()) • A.dir := by
  simp only [scalarLog,Chowla.Horizontal.polyLog,map_sum,Finsupp.finsetSum_apply,
    coefficients_monomial]
  rw [sum_eq_single (α ())]
  · rw [unit_single,Finsupp.single_eq_same]
  · intro j _ hj
    exact Finsupp.single_eq_of_ne (by
      intro he
      apply hj
      simpa using DFunLike.congr_fun he.symm ())
  · intro h
    rw [unit_single,Finsupp.single_eq_same,hf _ (by have := A.degree; simp at h;omega),zero_smul]

def line (f : ℕ → ℝ) (hf : ∀ j, w A.i < j → f j = 0) :
    PolyGroup D.filtration.realification :=
  ⟨⟨A.scalarLog f,by
    intro α
    rw [A.scalar_coeff f hf]
    have hw : Finsupp.weight wt α = α () := by
      conv_lhs => rw [←unit_single α,Finsupp.weight_single]
      simp [wt]
    rw [hw]
    rcases le_or_gt (α ()) (w A.i) with hj|hj
    · exact A.dir_mem _ hj _
    rw [hf _ hj,zero_smul]
    exact Submodule.zero_mem _⟩⟩

theorem line_coeff (f : ℕ → ℝ) (hf : ∀ j, w A.i < j → f j = 0) (α : Unit →₀ ℕ) :
    coefficients ((A.line f hf).coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)) α =
      f (α ()) • A.dir := A.scalar_coeff f hf α

def value (s : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range (s+1), (n:ℝ)^j * f j

theorem line_value (f : ℕ → ℝ) (hf : ∀ j, w A.i < j → f j = 0) (n : ℕ) :
    Chowla.Freeze.valAt D n (A.line f hf) =
      NilpotentLieBCHGroup.realBCHLine A.dir (value s f n) := by
  apply NilpotentLieBCHGroup.ext
  change eval (fun _ => ((n:ℤ):ℚ)) (A.scalarLog f) = (value s f n) • A.dir
  simp only [Int.cast_natCast]
  change Chowla.Horizontal.valAt (A.scalarLog f) n = _
  rw [scalarLog,Chowla.Horizontal.valAt_polyLog,value,sum_smul]
  refine sum_congr rfl fun j _ => ?_
  rw [←algebraMap_smul ℝ ((n:ℚ)^j),map_pow,map_natCast,mul_smul]

theorem dir_coeff (r : ℝ) (i : Fin d) :
    (D.basis.baseChange ℝ).repr (r • A.dir) i = if A.i = i then r else 0 := by
  simp [dir,Finsupp.single_apply,eq_comm]

end Axis
end Slicing

end
end AffineElliott
end
