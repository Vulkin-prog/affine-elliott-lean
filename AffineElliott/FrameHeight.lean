module

public import AffineElliott.FrameLayers
public import AffineElliott.HeightRules
public import Mathlib.Data.Fin.Tuple.Sort

/-! # Polynomial cost of the adapted Malcev frame -/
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

open LastBlock
variable {p : ℝ}

def gridCost (s d : ℕ) := bchIntegralDenominatorBound s + d^3*2 + 1
def frameCost (s d : ℕ) := gridCost s d + 2 + d
def cost (s d : ℕ) (p : ℝ) := exp ((frameCost s d:ℝ)*p)

theorem get_frame (hp : 1 ≤ p) (hD : D.GeometryComplexityLE p)
    (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) :
    ∃ A : Frame D w, Height p (gridCost s d) A.B := by
  let permute := (Tuple.sort w).symm
  have hc (i j k : Fin d) :
      RationalHeightLE (lieStructureConstants (D.basis.reindex permute) i j k) ⌈exp p⌉₊ := by
    rw [lieStructureConstants_reindex]
    exact rationalHeightLE_ceil_exp (hD.2.2.1 _ _ _)
  obtain ⟨B,hB,hd,hb,hs⟩ := exists_bch_stable_integral_grid (D.basis.reindex permute)
    D.filtration.lowerCentralSeries_eq_bot D.grid D.grid_pos hc
  refine ⟨⟨permute,Tuple.monotone_sort w,hw,B,hB,hd,hs⟩,?_⟩
  rw [Fintype.card_fin] at hb
  have hg : Height p 1 D.grid := by simpa [Height] using hD.2.1
  exact le_trans (Nat.cast_le.mpr hb)
    (((Height.bound hp (le_refl (bchIntegralDenominatorBound s))).mul
      ((Height.ceil hp).pow (zero_le_one.trans hp) (le_refl (d^3)))).mul hg)

theorem Q_two (s d : ℕ) (hp : 1 ≤ p) : 2 ≤ cost s d p := by
  have h : Height p (frameCost s d) 2 :=
    Height.bound hp (by unfold frameCost; omega)
  simpa [Height,cost] using h

theorem malcev (hp : 1 ≤ p) (hD : D.GeometryComplexityLE p)
    (hA : Height p (gridCost s d) A.B) (hs : 2 ≤ s) (hd : 1 ≤ d) :
    IsCoordMalcev s d (cost s d p) A.deg A.c := by
  refine ⟨by omega,hd,Q_two s d hp,Height.bound hp (by unfold frameCost; omega),
    A.deg_bounds,A.mono,A.triangular,A.skew,A.graded,?_,
    bch_assoc A.E A.triangular hs D.filtration.realification.lowerCentralSeries_eq_bot⟩
  intro i j k
  let q := lieStructureConstants D.basis (A.perm.symm i) (A.perm.symm j) (A.perm.symm k)
  have hq : RationalHeightLE q ⌈exp p⌉₊ := rationalHeightLE_ceil_exp (hD.2.2.1 _ _ _)
  have hb : RationalHeightLE (A.B:ℚ) A.B := by simp [RationalHeightLE,Nat.one_le_iff_ne_zero,A.pos.ne']
  have hx := hb.mul hq
  have hbound : Height p (frameCost s d) (A.B * ⌈exp p⌉₊) :=
    (hA.mul (Height.ceil hp)).mono (zero_le_one.trans hp) (Nat.le_add_right ..)
  refine ⟨A.B*q,by rw [A.const_eq,Rat.cast_mul,Rat.cast_natCast],?_,?_⟩
  · rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
    exact le_trans (Nat.cast_le.mpr hx.1) hbound
  · exact le_trans (Nat.cast_le.mpr hx.2) hbound

end Frame
end BCHCoordinates

end
end AffineElliott
end
