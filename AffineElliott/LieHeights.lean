module

public import AffineElliott.HeightRules
public import Chowla.LocalLift.QuotientModel

/-! # Linear bounds on logarithmic heights for Lie quotients -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open OAI.Erdos3
variable {p : ℝ} {a b c d h k n r : ℕ}

open Module
variable {m l u t : ℕ}

theorem Height.shrink (hf : Height p a h) (hle : n ≤ h) : Height p a n :=
  le_trans (Nat.cast_le.mpr hle) hf

theorem Height.join (hf : Height p a h) (hg : Height p b k) (hp : 0 ≤ p) :
    Height p (max a b) (max h k) := by
  unfold Height
  rw [Nat.cast_max]
  exact max_le (hf.mono hp (le_max_left ..)) (hg.mono hp (le_max_right ..))

def lieDegree (d a : ℕ) := (d^3+1) + d^3*(4*a)

theorem Height.lie (hf : Height p a h) (hp : 1 ≤ p) (hn : n ≤ d) :
    Height p (lieDegree d a) (rationalLieStructureHeight n h) := by
  have hp' := zero_le_one.trans hp
  have hr := Nat.pow_le_pow_left hn 3
  exact (Height.bound hp (Nat.succ_le_succ hr)).mul
    ((hf.pow hp' (le_refl 4)).pow hp' hr)

def structureDegree (d a : ℕ) :=
  lieDegree d (max a (max (kernelDegree d a) (solveDegree d (kernelDegree d a))))

theorem Height.quotient (hf : Height p a h) (hp : 1 ≤ p) (hn : n ≤ d) (ht : t ≤ d)
    (hm : m ≤ d) : Height p (structureDegree d a) (rationalLieStructureHeight n
      (max h (max (rationalKernelHeight t h)
        (rationalSolveHeight m (rationalKernelHeight t h))))) := by
  have hk := hf.kernel hp ht
  have hp' := zero_le_one.trans hp
  exact (hf.join (hk.join (hk.solve hp hm) hp') hp').lie hp hn

def coordinateDegree (d a b : ℕ) := d+1 + d*(b+a)

theorem Height.coord (hf : Height p a h) (hg : Height p b k) (hp : 1 ≤ p) (hn : n ≤ d) :
    Height p (coordinateDegree d a b) ((n+1)*(k*h)^n) :=
  (Height.bound hp (Nat.succ_le_succ hn)).mul ((hg.mul hf).pow (zero_le_one.trans hp) hn)

def gridDegree (d a b : ℕ) := b + (d*d*a + d*d*solveDegree d a)

/-- The matrix and a right inverse control the two lattice inclusions. -/
theorem image_grid {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (D : Matrix κ ι ℚ) (hsurj : Function.Surjective D.mulVec)
    (hpos : 1 ≤ h) (hlpos : 0 < l) (hD : ∀ i j, RationalHeightLE (D i j) h)
    (Γ : Set (ι → ℚ)) (hinner : scaledIntegerGrid l ⊆ Γ) (houter : Γ ⊆ denominatorGrid l)
    (hp : 1 ≤ p) (hn : Fintype.card ι ≤ d) (hm : Fintype.card κ ≤ d)
    (hh : Height p a h) (hl : Height p b l) :
    ∃ L : ℕ, 0 < L ∧ Height p (gridDegree d a b) L ∧
      scaledIntegerGrid L ⊆ D.mulVec '' Γ ∧ D.mulVec '' Γ ⊆ denominatorGrid L := by
  classical
  obtain ⟨S,hDS,hS⟩ := exists_bounded_rational_section D hsurj hpos hD
  have hp' := zero_le_one.trans hp
  refine ⟨l * (matrixDenominator D * matrixDenominator S),
    Nat.mul_pos hlpos (Nat.mul_pos (matrixDenominator_pos D) (matrixDenominator_pos S)),
    hl.mul ?_, rational_image_grid_transport D S hDS l Γ hinner houter⟩
  have hc := Nat.mul_le_mul (matrixDenominator_le D hD) (matrixDenominator_le S hS)
  exact ((hh.pow hp' (Nat.mul_le_mul hm hn)).mul
    ((hh.solve hp hm).pow hp' (Nat.mul_le_mul hn hm))).shrink hc

end LastBlock

end
end AffineElliott
end
