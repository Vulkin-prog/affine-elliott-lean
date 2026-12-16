module

public import AffineElliott.AxisSplit
public import Chowla.StepDrop.Transport

/-! # The horizontal kernel inherits the original filtration weights -/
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

abbrev K := Chowla.Horizontal.kernel A.hor
abbrev F := D.filtration.restrictLieSubalgebra A.K

def U : L := (A.χ (D.basis A.i))⁻¹ • D.basis A.i

theorem unit_form : A.χ A.U = 1 := by simp [U,A.nz]

def P : L →ₗ[ℚ] A.K := Chowla.Horizontal.project A.hor A.U A.unit_form

theorem P_apply (x : L) : (A.P x:L) = x - A.χ x • A.U := rfl

theorem P_pivot : A.P (D.basis A.i) = 0 := by
  apply Subtype.ext
  rw [A.P_apply,U,smul_inv_smul₀ A.nz,sub_self]
  rfl

theorem P_basis_filtered {j : ℕ} (i : Fin d) (hi : j ≤ w i) :
    A.P (D.basis i) ∈ A.F.layer j := by
  change (A.P (D.basis i):L) ∈ D.filtration.layer j
  rw [A.P_apply,A.layers]
  refine Submodule.sub_mem _ (Submodule.subset_span ⟨i,hi,rfl⟩) ?_
  by_cases he : A.χ (D.basis i) = 0
  · rw [he,zero_smul];exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.subset_span ⟨A.i,hi.trans (A.last i he),rfl⟩))

theorem P_filtered : Filtered D.filtration A.F A.P := by
  intro j
  change D.filtration.layer j ≤ (A.F.layer j).comap A.P
  rw [A.layers j,Submodule.span_le]
  rintro _ ⟨i,hi,rfl⟩
  exact A.P_basis_filtered i hi

theorem incl_filtered : Filtered A.F D.filtration A.K.incl.toLinearMap :=
  fun _ _ h => h

theorem P_coord (i j : Fin d) (hj : j ≠ A.i) :
    D.basis.repr (A.P (D.basis i):L) j = if i = j then 1 else 0 := by
  simp [A.P_apply,U,Finsupp.single_apply,hj,eq_comm]

theorem induced_layers {e : ℕ} (b : Basis (Fin e) ℚ A.K)
    (hsel : ∀ i, ∃ j, (b i:L) = (A.P (D.basis j):L)) :
    ∃ v : Fin e → ℕ, ∀ k, A.F.layer k = Submodule.span ℚ (b '' {j | k ≤ v j}) := by
  choose r hr using hsel
  have hi (j) : r j ≠ A.i := by
    intro h
    have he := hr j
    rw [h,A.P_pivot] at he
    exact b.ne_zero j (Subtype.ext he)
  have hinj : Function.Injective r := by
    intro i j he
    apply b.injective
    apply Subtype.ext
    rw [hr,hr,he]
  have hcoord (x : A.K) (j : Fin e) : D.basis.repr (x:L) (r j) = b.repr x j := by
    conv_lhs => rw [←b.sum_repr x]
    change D.basis.repr (A.K.incl (∑ i, b.repr x i • b i)) (r j) = _
    simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
    change (∑ i, b.repr x i * D.basis.repr (b i:L) (r j)) = _
    simp [hr,A.P_coord _ _ (hi j),hinj.eq_iff]
  refine ⟨fun j => w (r j),fun k => le_antisymm ?_ ?_⟩
  · intro x hx
    change (x:L) ∈ D.filtration.layer k at hx
    rw [A.layers,D.basis.mem_span_image] at hx
    rw [b.mem_span_image]
    intro j hj
    apply hx
    rw [Finset.mem_coe,Finsupp.mem_support_iff,hcoord]
    exact Finsupp.mem_support_iff.mp hj
  · rw [Submodule.span_le]
    rintro _ ⟨j,hj,rfl⟩
    rw [show b j = A.P (D.basis (r j)) from Subtype.ext (hr j)]
    exact A.P_basis_filtered _ hj

end Axis
end Slicing

end
end AffineElliott
end
