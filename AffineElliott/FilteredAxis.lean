module

public import AffineElliott.AxisApproximation

/-! # A pivot in the last layer seen by the horizontal character -/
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

variable {g : D.filtration.realification.PolynomialOrbit wt}

structure Axis (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ)
    (g : D.filtration.realification.PolynomialOrbit wt) (H p : ℝ) where
  layers : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})
  χ : L →ₗ[ℚ] ℚ
  hor : Horizontal χ
  height : ∀ i, rationalLogHeight (χ (D.basis i)) ≤ p
  i : Fin d
  nz : χ (D.basis i) ≠ 0
  last : ∀ j, χ (D.basis j) ≠ 0 → w j ≤ w i
  m : ℕ
  pos : 0 < m
  price : (m:ℝ) ≤ exp p
  z : ℕ → ℤ
  a : ℕ → ℝ
  small : ∀ j, |a j| * H^j ≤ exp p
  vanish : ∀ j, w i < j → a j = 0 ∧ z j = 0
  exact_form : ∀ j, realForm χ (term g j) =
    (χ (D.basis i):ℝ) * (a j + (z j:ℝ)/m)

theorem pivot {χ : L →ₗ[ℚ] ℚ} (hχ : χ ≠ 0) (D : RationalFilteredNilmanifold L s d)
    (w : Fin d → ℕ) :
    ∃ i, χ (D.basis i) ≠ 0 ∧ ∀ j, χ (D.basis j) ≠ 0 → w j ≤ w i := by
  let S := univ.filter (fun i => χ (D.basis i) ≠ 0)
  have hS : S.Nonempty := by
    by_contra h
    apply hχ
    apply D.basis.ext
    intro j
    by_contra hn
    exact h ⟨j,mem_filter.mpr ⟨mem_univ j,hn⟩⟩
  obtain ⟨i,hi,he⟩ := exists_max_image S w hS
  exact ⟨i,(mem_filter.mp hi).2,fun j hj => he j (mem_filter.mpr ⟨mem_univ j,hj⟩)⟩

theorem above_pivot (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ)
    (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    {χ : L →ₗ[ℚ] ℚ} {i : Fin d} (hi : ∀ j, χ (D.basis j) ≠ 0 → w j ≤ w i)
    {j : ℕ} (hj : w i < j) (x : ℝ ⊗[ℚ] L) (hx : x ∈ D.filtration.realification.layer j) :
    realForm χ x = 0 := by
  change x ∈ (D.filtration.realLayer j).toSubmodule at hx
  rw [Chowla.OrbitReduction.real_layer _ _ _ hw,(D.basis.baseChange ℝ).mem_span_image] at hx
  rw [realForm_expand D.basis]
  refine sum_eq_zero fun k _ => ?_
  by_cases h : χ (D.basis k) = 0
  · rw [h,Rat.cast_zero,mul_zero]
  have he : (D.basis.baseChange ℝ).repr x k = 0 := by
    by_contra hn
    exact (not_le_of_gt (lt_of_le_of_lt (hi k h) hj)) (hx (Finsupp.mem_support_iff.mpr hn))
  rw [he,zero_mul]

theorem degree_le (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ)
    (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    (i : Fin d) : w i ≤ s := by
  by_contra! hi
  have h : D.basis i ∈ D.filtration.layer (s+1) := by
    rw [hw]
    exact Submodule.subset_span ⟨i,hi,rfl⟩
  rw [D.filtration.terminal,Submodule.mem_bot] at h
  exact D.basis.ne_zero i h

theorem liftCost_one (s : ℕ) : 1 ≤ (liftCost s:ℝ) := by
  exact_mod_cast (show 1 ≤ liftCost s by unfold liftCost;omega)

theorem int_height {z : ℤ} (hp : 0 ≤ p) (hz : |(z:ℝ)| ≤ exp p) :
    rationalLogHeight (z:ℚ) ≤ p := by
  unfold rationalLogHeight
  rw [Real.log_le_iff_le_exp (by positivity)]
  simpa using And.intro hz (one_le_exp hp)

end Slicing

end
end AffineElliott
end
