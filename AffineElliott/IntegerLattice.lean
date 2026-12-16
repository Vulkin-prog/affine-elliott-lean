module

public import PaperLib.Dynamics.NilfactorGowers.MalcevQuotient

/-! # First and second kind integer coordinates -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace BCHCoordinates
open QuotientGroup
variable {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}

def IntegralVec (x : Fin d → ℝ) : Prop := ∀ r, ∃ z : ℤ, x r = z

theorem integral_zero : IntegralVec (0 : Fin d → ℝ) := fun _ => ⟨0,Int.cast_zero.symm⟩

def ClosedGrid (c : Fin d → Fin d → Fin d → ℝ) : Prop :=
  ∀ {x y : Fin d → ℝ}, IntegralVec x → IntegralVec y → IntegralVec (bchCoord c x y)

namespace ClosedGrid

theorem toExpAux (h : ClosedGrid c) {x : Fin d → ℝ} (hx : IntegralVec x) (m : ℕ) :
    IntegralVec (malcevToExpAux c x m) := by
  induction m with
  | zero => exact integral_zero
  | succ m ih =>
    rw [malcevToExpAux_succ]
    split
    · rename_i hm
      apply h ih
      intro i
      by_cases hi : i = ⟨m,hm⟩
      · subst i
        rw [Pi.single_eq_same]
        exact hx _
      · rw [Pi.single_eq_of_ne hi]
        exact ⟨0,Int.cast_zero.symm⟩
    · exact ih

theorem toExp (h : ClosedGrid c) {x : Fin d → ℝ} (hx : IntegralVec x) :
    IntegralVec (malcevToExp c x) := h.toExpAux hx d

theorem fromExpAux (h : ClosedGrid c) {x : Fin d → ℝ} (hx : IntegralVec x) (m : ℕ) :
    IntegralVec (expToMalcevAux c x m) := by
  induction m with
  | zero => exact integral_zero
  | succ m ih =>
    intro i
    rw [expToMalcevAux_succ]
    split
    · exact ih i
    split
    · obtain ⟨a,ha⟩ := hx i
      obtain ⟨b,hb⟩ := h.toExpAux ih m i
      exact ⟨a-b,by rw [ha,hb,Int.cast_sub]⟩
    · exact ⟨0,Int.cast_zero.symm⟩

theorem fromExp (h : ClosedGrid c) {x : Fin d → ℝ} (hx : IntegralVec x) :
    IntegralVec (expToMalcev c x) := h.fromExpAux hx d

theorem lattice (h : ClosedGrid c) : IsCoordLattice c := by
  have hi (x : Fin d → ℤ) : IntegralVec (fun i => (x i:ℝ)) := fun i => ⟨x i,rfl⟩
  constructor
  · intro x y
    exact h.fromExp (h (h.toExp (hi x)) (h.toExp (hi y)))
  · intro x
    apply h.fromExp
    intro i
    obtain ⟨z,hz⟩ := h.toExp (hi x) i
    exact ⟨-z,by rw [Pi.neg_apply, hz, Int.cast_neg]⟩

end ClosedGrid
end BCHCoordinates

end
end AffineElliott
end
