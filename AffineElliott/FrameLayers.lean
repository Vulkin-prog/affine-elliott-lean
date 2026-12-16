module

public import AffineElliott.CoordinateFrame

/-! # Adapted layers and upper triangular brackets -/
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

include A in
theorem weight (i : Fin d) : 1 ≤ w i ∧ w i ≤ s := by
  have h : D.basis i ∈ D.filtration.layer 1 := by rw [D.filtration.one_eq_top]; trivial
  rw [A.layers, D.basis.mem_span_image] at h
  constructor
  · apply h
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    simp
  · by_contra! hi
    have hi' : D.basis i ∈ D.filtration.layer (s+1) := by
      rw [A.layers]
      exact Submodule.subset_span ⟨i,hi,rfl⟩
    rw [D.filtration.terminal,Submodule.mem_bot] at hi'
    exact D.basis.ne_zero i hi'

theorem deg_bounds (i : Fin d) : 1 ≤ A.deg i ∧ A.deg i ≤ s :=
  A.weight (A.perm.symm i)

theorem mono : Monotone A.deg := A.sorted

theorem graded (i j k : Fin d) (hne : A.c i j k ≠ 0) :
    A.deg i + A.deg j ≤ A.deg k := by
  have hi (a : Fin d) : D.basis a ∈ D.filtration.layer (w a) := by
    rw [A.layers]
    exact Submodule.subset_span ⟨a,le_refl (w a),rfl⟩
  have hm := D.filtration.lie_mem (hi (A.perm.symm i)) (hi (A.perm.symm j))
  rw [A.layers,D.basis.mem_span_image] at hm
  apply hm
  rw [Finset.mem_coe,Finsupp.mem_support_iff]
  intro h
  apply hne
  rw [A.const_eq,lieStructureConstants,h,Rat.cast_zero,mul_zero]

theorem triangular : Triangular A.E := by
  intro i j k hk
  by_contra hn
  have hw := A.graded i j k hn
  have hh := A.mono hk
  rw [A.mono.map_max] at hh
  have h1 := (A.deg_bounds i).1
  have h2 := (A.deg_bounds j).1
  omega

theorem skew (i j k : Fin d) : A.c i j k = -A.c j i k := by
  unfold c constants
  rw [← lie_skew (A.E i) (A.E j),map_neg,Finsupp.neg_apply]

theorem lattice (hs : 2 ≤ s) : IsCoordLattice A.c := ClosedGrid.lattice (A.closed A.triangular hs)

end Frame
end BCHCoordinates

end
end AffineElliott
end
