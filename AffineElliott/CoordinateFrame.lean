module

public import AffineElliott.IntegerLattice
public import AffineElliott.CoordinateBCH
public import OAI.Combinatorics.Progressions.Nilpotent.NiltestBasepointNormalization
public import OAI.Combinatorics.Progressions.Nilpotent.BCHOuterGridChangeBasis

/-! # Compatible rational frames for the lattice -/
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

/-- Reorder the given basis by filtration weight, and pass to an integral
sublattice with one common dilation. -/
structure Frame (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ) where
  perm : Equiv.Perm (Fin d)
  sorted : Monotone (fun i => w (perm.symm i))
  layers : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})
  B : ℕ
  pos : 0 < B
  div : D.grid ∣ B
  stable : ∀ a ∈ coordinateGridModule (D.basis.reindex perm) B,
    ∀ b ∈ coordinateGridModule (D.basis.reindex perm) B,
    lieBCH s a b ∈ coordinateGridModule (D.basis.reindex perm) B

namespace Frame
variable (A : Frame D w)
def deg (i : Fin d) : ℕ := w (A.perm.symm i)
def b := D.basis.reindex A.perm
def e := A.b.map (LinearEquiv.smulOfNeZero ℚ L (A.B : ℚ) (by exact_mod_cast A.pos.ne'))
def E := A.e.baseChange ℝ
def c := constants A.E

theorem b_apply (i : Fin d) : A.b i = D.basis (A.perm.symm i) :=
  Basis.reindex_apply _ _ _

theorem e_apply (i : Fin d) : A.e i = (A.B:ℚ) • A.b i := by
  rw [e,Basis.map_apply]
  rfl

theorem repr_eq (x : L) (i : Fin d) :
    (A.B:ℚ) * A.e.repr x i = A.b.repr x i := by
  have h : (A.B:ℚ) ≠ 0 := by exact_mod_cast A.pos.ne'
  have hh := (LinearEquiv.smulOfNeZero ℚ L (A.B:ℚ) h).apply_symm_apply x
  let y := (LinearEquiv.smulOfNeZero ℚ L (A.B:ℚ) h).symm x
  have hy : (A.B:ℚ) • y = x := hh
  change (A.B:ℚ) * A.b.repr y i = _
  rw [←smul_eq_mul,←Finsupp.smul_apply,←map_smul,hy]

theorem coord_eq (x : L) (i : Fin d) :
    A.E.equivFun (rationalLieInclusion x) i = (A.e.repr x i:ℝ) :=
  rationalLieInclusion_coordinates _ _ _

theorem const_eq (i j k : Fin d) :
    A.c i j k = A.B * (lieStructureConstants D.basis (A.perm.symm i)
      (A.perm.symm j) (A.perm.symm k):ℝ) := by
  have h : A.e.repr ⁅A.e i,A.e j⁆ k =
      (A.B:ℚ) * lieStructureConstants A.b i j k := by
    apply mul_left_cancel₀ (show (A.B:ℚ) ≠ 0 by exact_mod_cast A.pos.ne')
    rw [A.repr_eq,A.e_apply,A.e_apply,smul_lie,lie_smul,map_smul,map_smul,
      Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul]
    rfl
  have hE (r : Fin d) : A.E r = rationalLieInclusion (A.e r) := by
    rw [E,Basis.baseChange_apply]
    rfl
  unfold c constants
  rw [hE,hE]
  change A.E.equivFun ⁅rationalLieInclusion (A.e i),rationalLieInclusion (A.e j)⁆ k = _
  rw [←LieHom.map_lie,A.coord_eq,h,b,lieStructureConstants_reindex,Rat.cast_mul,Rat.cast_natCast]

theorem coord_grid (x : L) :
    x ∈ coordinateGridModule A.b A.B ↔ IntegralVec (A.E.equivFun (rationalLieInclusion x)) := by
  constructor
  · rintro ⟨z,hz⟩ i
    refine ⟨z i,?_⟩
    have hi : A.e.repr x i = (z i:ℚ) := by
      apply mul_left_cancel₀ (show (A.B:ℚ) ≠ 0 by exact_mod_cast A.pos.ne')
      rw [A.repr_eq]
      exact congrFun hz i
    rw [A.coord_eq,hi,Rat.cast_intCast]
  · intro h
    choose z hz using h
    refine ⟨z,?_⟩
    funext i
    change A.b.repr x i = (A.B:ℚ) * (z i:ℚ)
    have hi := hz i
    rw [A.coord_eq] at hi
    rw [← A.repr_eq]
    congr 1
    exact_mod_cast hi

theorem lift_integral {x : Fin d → ℝ} (hx : IntegralVec x) :
    ∃ a ∈ coordinateGridModule A.b A.B, A.E.equivFun (rationalLieInclusion a) = x := by
  choose z hz using (show IntegralVec x from hx)
  let a := A.e.equivFun.symm fun i => (z i:ℚ)
  have ha : A.E.equivFun (rationalLieInclusion a) = x := by
    funext i
    rw [A.coord_eq,hz i,←Basis.equivFun_apply,LinearEquiv.apply_symm_apply,Rat.cast_intCast]
  exact ⟨a,(A.coord_grid a).mpr (ha.symm ▸ hx),ha⟩

theorem closed (ht : Triangular A.E) (hs : 2 ≤ s) : ClosedGrid A.c := by
  intro x y hx hy
  obtain ⟨a,ha,rfl⟩ := A.lift_integral hx
  obtain ⟨b,hb,rfl⟩ := A.lift_integral hy
  have h := (A.coord_grid _).mp (A.stable a ha b hb)
  rw [map_lieBCH,bch_eq A.E ht hs D.filtration.realification.lowerCentralSeries_eq_bot] at h
  exact h

end Frame
end BCHCoordinates

end
end AffineElliott
end
