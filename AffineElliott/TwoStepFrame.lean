module

public import AffineElliott.FixedAlternatives
public import Chowla.Subdirect.Projection

/-! # Two-step frames at fixed dimension and linear logarithmic cost -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Subdirect
open LieModule Module OAI.Erdos3
open scoped TensorProduct
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {p r q : ℝ} {F : Frame L m}

structure FrameSize (F : Frame L m) (e : Basis (Fin m) ℚ L) (p : ℝ) : Prop where
  horizontal : ∀ i j, rationalLogHeight (F.horizontal (e i) j) ≤ p
  scalar : ∀ i, rationalLogHeight (F.scalar (e i)) ≤ p
  bracket : F.bracket.Bounded (exp p)

def frameInverse (m : ℕ) := solveDegree m (bracketDegree 2 m 1)
def frameMatrix (m : ℕ) := m*m*lieDegree m (max (bracketDegree 2 m 1) (frameInverse m))
def frameDegree (m : ℕ) := 2 + frameMatrix m + frameInverse m

theorem frame_two (hnil : layer L s = ⊥) (hna : ∃ x y : L, ⁅x,y⁆ ≠ 0)
    (hp : 1 ≤ p) (hq : (frameDegree m:ℝ)*p ≤ q)
    (hc : ∀ i j k, rationalLogHeight (lieStructureConstants e i j k) ≤ p) :
    ∃ F : Frame L m, FrameSize F e q := by
  let H := ⌊exp p⌋₊
  let J := lieCoordinateHeight m H 2
  let D := rationalSolveHeight m J
  let T := rationalLieStructureHeight m (max J D)
  have hp₀ := zero_le_one.trans hp
  have hH : Height p 1 H := by simpa [Height] using Nat.floor_le (exp_pos p).le
  have hJ : Height p (bracketDegree 2 m 1) J := hH.bracket hp le_rfl 2
  have hD : Height p (frameInverse m) D := hJ.solve hp le_rfl
  have hT : Height p (lieDegree m (max (bracketDegree 2 m 1) (frameInverse m))) T :=
    (hJ.join hD hp₀).lie hp le_rfl
  have hc' := fun i j k => (height_floor_exp _ _).mpr (hc i j k)
  obtain ⟨F,hb⟩ := frame_exists hnil hna hc'
  have hJ₀ : 1 ≤ J := lieCoordinateHeight_pos _ _ _
  have hi := inverse_basis_entries_height e F.b hJ₀ hb
  have ht := basis_change_structure_height e F.b hJ₀ hb
    (fun i j k => (hc' i j k).mono (input_le_layer_cost m H 2))
  rw [Fintype.card_fin] at hi ht
  have ha : ∀ i, RationalHeightLE (F.array i) T :=
    fun i => ht (F.index i.1) (F.index i.2) F.central
  have hA : Height p (frameMatrix m) (T ^ Fintype.card (Fin F.k × Fin F.k)) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact hT.pow hp₀ (Nat.mul_le_mul F.hk.le F.hk.le)
  have hd : Height p (frameMatrix m) F.den :=
    hA.shrink (arrayDenominator_le F.array (fun i => (ha i).2))
  have liftHeight {l : ℕ} (h : Height p (frameDegree m) l) : (l:ℝ) ≤ exp q :=
    le_trans h (exp_le_exp.mpr hq)
  refine ⟨F,⟨fun i j => logHeight_le (hi i (F.index j)) (liftHeight
    (hD.mono hp₀ (by unfold frameDegree; omega))),?_,?_⟩⟩
  · intro i
    have hu : RationalHeightLE ((2 * F.den : ℕ) : ℚ) (2 * F.den) := by
      have hn (n : ℕ) (hn : 0 < n) : RationalHeightLE (n : ℚ) n := by
        simpa [RationalHeightLE] using (show 1 ≤ n from hn)
      exact hn _ (Nat.mul_pos (by decide) F.den_pos)
    push_cast at hu
    exact logHeight_le (hu.mul (hi i F.central)) (liftHeight
      (((Height.bound hp (le_refl 2)).mul hd).mul hD))
  · intro i j
    have hM : (((F.bracket.M i j).natAbs : ℕ) : ℝ) ≤ exp q := liftHeight
      ((hA.shrink (clearedArray_natAbs_le F.array ha (i,j))).mono hp₀
        (by unfold frameDegree; omega))
    simpa using hM

end LastBlock

end
end AffineElliott
end
