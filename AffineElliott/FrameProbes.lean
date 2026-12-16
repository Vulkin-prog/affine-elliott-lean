module

public import AffineElliott.TwoStepFrame
public import Chowla.Subdirect.Samples

/-! # Clearing and pulling back the horizontal and scalar rows -/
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

variable {φ : L ≃ₗ⁅ℚ⁆ L}

theorem height_floor {a : ℕ} : Height p a ⌊exp ((a:ℝ)*p)⌋₊ :=
  Nat.floor_le (exp_pos _).le

theorem height_floor_one : Height p 1 ⌊exp p⌋₊ := by
  simpa using height_floor (a:=1) (p:=p)

theorem dot_height {k a b : ℕ} {x y : Fin k → ℚ} (hp : 1 ≤ p) (hk : k ≤ m)
    (hx : ∀ i, rationalLogHeight (x i) ≤ (a:ℝ)*p)
    (hy : ∀ i, rationalLogHeight (y i) ≤ (b:ℝ)*p) :
    rationalLogHeight (∑ i, x i * y i) ≤ (coordinateDegree m b a:ℝ)*p := by
  have h := rationalHeightLE_sum (fun i => x i * y i) (fun i =>
    ((height_floor_exp _ _).mpr (hx i)).mul ((height_floor_exp _ _).mpr (hy i)))
  rw [Fintype.card_fin] at h
  exact logHeight_le h (height_floor.coord height_floor hp hk)

theorem frame_identity (e : Basis (Fin m) ℚ L) (hp : 0 ≤ p) :
    ∀ i j, rationalLogHeight (e.repr ((LieEquiv.refl : L ≃ₗ⁅ℚ⁆ L) (e i)) j) ≤ p := by
  intro i j
  have h : RationalHeightLE (e.repr (e i) j) 1 := by
    by_cases hij : i = j
    · subst j
      simp [RationalHeightLE]
    · simp [RationalHeightLE, hij]
  exact logHeight_le h (by simpa using Real.one_le_exp_iff.mpr hp)

theorem frame_transport (hp : 0 ≤ p)
    (hφ : ∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ p) (i : Bool) :
    ∀ a b, rationalLogHeight (e.repr (transport φ i (e a)) b) ≤ p := by
  cases i
  · exact frame_identity e hp
  · exact hφ

def probeDegree (m : ℕ) := coordinateDegree m 1 1
def pullDegree (m : ℕ) := coordinateDegree m (probeDegree m) 1
def commonDegree (m : ℕ) := 2*((m+1)*m)*probeDegree m

theorem FrameSize.probe (hF : FrameSize F e p) (hp : 1 ≤ p)
    (hφ : ∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ p)
    (i : Option (Fin F.k)) (j : Fin m) :
    rationalLogHeight (F.probe φ i (e j)) ≤ (probeDegree m:ℝ)*p := by
  have h (u : Fin m) : rationalLogHeight (F.component i (e u)) ≤ p := by
    cases i with
    | none => exact hF.scalar u
    | some a => exact hF.horizontal u a
  change rationalLogHeight (F.component i (φ (e j))) ≤ _
  rw [← e.sum_repr (φ (e j))]
  simp only [map_sum,map_smul,smul_eq_mul]
  exact dot_height (a:=1) (b:=1) hp le_rfl (by simpa using hφ j) (by simpa using h)

theorem FrameSize.common (hF : FrameSize F e p) (hp : 1 ≤ p)
    (hφ : ∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ p) :
    (F.common φ e:ℝ) ≤ exp ((commonDegree m:ℝ)*p) := by
  have hb := arrayDenominator_le (F.allEntries φ e) (H := ⌊exp ((probeDegree m:ℝ)*p)⌋₊)
    (fun i => ((height_floor_exp _ _).mpr
      (hF.probe hp (frame_transport (zero_le_one.trans hp) hφ i.1) i.2.1 i.2.2)).2)
  apply (Nat.cast_le.mpr hb).trans
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_option,
    Fintype.card_bool,Fintype.card_fin,Fintype.card_fin]
  exact height_floor.pow (zero_le_one.trans hp)
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right m (Nat.succ_le_succ F.hk.le)))

theorem FrameSize.pull (hF : FrameSize F e p) (hp : 1 ≤ p)
    (hφ : ∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ p)
    (c : Fin F.k → ℤ) (hc : ∀ i, |(c i : ℝ)| ≤ exp p) (j : Fin m) :
    rationalLogHeight (F.pullAlong c φ (e j)) ≤ (pullDegree m:ℝ)*p := by
  rw [F.pullAlong_apply]
  refine dot_height (a:=1) (b:=probeDegree m) hp F.hk.le ?_
    (fun i => hF.probe hp hφ (some i) j)
  intro i
  have hi : (c i).natAbs ≤ ⌊exp p⌋₊ := Nat.le_floor (by simpa using hc i)
  have ho : 1 ≤ ⌊exp p⌋₊ := Nat.le_floor (by simpa using one_le_exp_iff.mpr (zero_le_one.trans hp))
  rw [Nat.cast_one,one_mul]
  apply (height_floor_exp _ _).mp
  simpa only [RationalHeightLE,Rat.num_intCast,Rat.den_intCast] using And.intro hi ho

end LastBlock

end
end AffineElliott
end
