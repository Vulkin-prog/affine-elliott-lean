module

public import AffineElliott.PatchConjugate
public import AffineElliott.ClassSwitch

/-! # Reading a periodic patch function from the original integer lattice -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
variable {ι J : Type} [Fintype ι] [Fintype J] {u : ι → ℤ} {P : Patch} {M q : ℕ}
    {X Y : ℕ → ℝ} {U T : ℕ → (ι → ℤ) → ℂ}
    {F : ℕ → (ι → ZMod M) → (ι → ℝ) → ℂ} {f : ℕ → ℕ → ℂ}
    {v : J → ι → ℤ} {g g' : ℕ → J → ℕ → ℂ} {K : Set (ι → ℝ)}

def Patch.address (P : Patch) (q : ℕ) (u : ι → ℤ) (r : ι → ZMod (P.h*q)) : ℕ :=
  ((P.p : ZMod (P.h*q)) * (reduce (P.h*q) u ⬝ᵥ r) - P.r).val / P.h

theorem Patch.address_eq {n : ι → ℤ} {m : ℕ}
    (h : (P.p:ℤ)*(u ⬝ᵥ n) = P.h*m+P.r) (q : ℕ) :
    P.address q u (reduce (P.h*q) n) = m%q := by
  have he : (P.p : ZMod (P.h*q)) * ((u ⬝ᵥ n : ℤ) : ZMod (P.h*q)) - P.r =
      ((P.h*m : ℕ) : ZMod (P.h*q)) := by
    rw [← Int.cast_natCast (R:=ZMod (P.h*q)) P.p,← Int.cast_mul,h]
    simp
  rw [address,reduce_dot,he,ZMod.val_natCast,Nat.mul_mod_mul_left,Nat.mul_div_cancel_left _ P.pos]

def multiplyProfile (F : ℕ → (ι → ZMod M) → (ι → ℝ) → ℂ)
    (w : ℕ → (ι → ZMod q) → ℂ) :=
  fun i r z => refineProfile (dvd_mul_right M q) F i r z * w i (project (dvd_mul_left q M) r)

theorem Test.periodic (h : Test X U F) {w : ℕ → (ι → ZMod q) → ℂ} (hw : BoundedWeight w) :
    Test X (fun i n => U i n * w i (reduce q n)) (multiplyProfile F w) := by
  apply (h.refine (dvd_mul_right M q)).mul
  refine ⟨?_,hw.mono fun i hi n => hi _,hw.mono fun i hi r => ⟨measurable_const,fun z => hi _⟩⟩
  unfold Tracks
  filter_upwards with z k hk p hp
  simp [project_reduce]

def Patch.read (P : Patch) (q : ℕ) (u : ι → ℤ) (A : ℕ → ℕ → ℂ) :=
  fun i (r : ι → ZMod (P.h*q)) => A i (P.address q u r)

theorem Patch.read_eq {A : ℕ → ℕ → ℂ} {n : ι → ℤ} {x : ℝ} {i : ℕ}
    (h : P.contains u x n) (hx : 4 ≤ x) (hw : Weight q (A i)) :
    P.read q u A i (reduce (P.h*q) n) = A i (index P (u ⬝ᵥ n)) := by
  obtain ⟨m,_,he⟩ := P.contains_index hx h
  rw [read,address_eq he,index_eq he,periodic_mod hw.1]

theorem Test.read (h : Test X U F) (P : Patch) (hu : u ≠ 0)
    {A : ℕ → ℕ → ℂ} (hw : ∀ᶠ i in atTop, Weight q (A i)) :
    Test X (fun i n => Directions.part P u X U i n * P.read q u A i (reduce (P.h*q) n))
      (multiplyProfile (realPart P u F) (P.read q u A)) :=
  (h.part P hu).periodic (hw.mono fun _ hi _ => hi.2 _)

end Directions

end
end AffineElliott
end
