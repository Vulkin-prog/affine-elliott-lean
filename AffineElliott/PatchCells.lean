module

public import AffineElliott.LatticeControl

/-! # An exact disjoint partition of positive projections into dyadic patches -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open MeasureTheory
variable {ι : Type} [Fintype ι] {u : ι → ℤ} {P : Patch} {x c C : ℝ} {p : ℕ}
    {X : ℕ → ℝ} {M : ℕ} {U : ℕ → (ι → ℤ) → ℂ}
    {F : ℕ → (ι → ZMod M) → (ι → ℝ) → ℂ}

def location (p : ℕ) (u : ι → ℤ) (z : ι → ℝ) := (3/4)*(p:ℝ)*form u z

def slot (p h : ℕ) (u : ι → ℤ) (y : ι → ZMod h) :=
  ((p : ZMod h) * (reduce h u ⬝ᵥ y)).val

def Patch.cell (P : Patch) (u : ι → ℤ) (y : ι → ZMod P.h) (z : ι → ℝ) :=
  location P.p u z ∈ Set.Ico (P.h:ℝ) ((P.h:ℝ)+1) ∧ slot P.p P.h u y = P.r

def Patch.contains (P : Patch) (u : ι → ℤ) (x : ℝ) (n : ι → ℤ) :=
  P.cell u (reduce P.h n) (scaled x n)

theorem slot_mod (p h : ℕ) (hh : 0 < h) (u n : ι → ℤ) :
    (slot p h u (reduce h n) : ℤ) = ((p:ℤ)*(u ⬝ᵥ n)) % h := by
  let _ : NeZero h := ⟨hh.ne'⟩
  rw [slot,reduce_dot,← ZMod.val_intCast,Int.cast_mul,Int.cast_natCast]

theorem Patch.contains_index (hx : 4 ≤ x) {n : ι → ℤ} (he : P.contains u x n) :
    ∃ m ∈ closedDyad x, (P.p:ℤ)*(u ⬝ᵥ n) = P.h*m+P.r := by
  obtain ⟨⟨hl,hu⟩,hr⟩ := he
  have hh : 2 ≤ (P.h:ℝ) := by exact_mod_cast P.step
  have hp : (P.r:ℝ) < P.h := by exact_mod_cast P.offset
  have hx' : 0 < x := by linarith
  have ht := slot_mod P.p P.h P.pos u n
  rw [hr] at ht
  let m := ((P.p:ℤ)*(u ⬝ᵥ n)) / P.h
  have hm : (P.p:ℤ)*(u ⬝ᵥ n) = P.h*m+P.r := by
    rw [ht, mul_comm (P.h:ℤ) m]
    exact (Int.ediv_mul_add_emod _ _).symm
  have h₀ : (P.p:ℝ)*((u ⬝ᵥ n:ℤ):ℝ) = P.h*(m:ℝ)+P.r := by exact_mod_cast hm
  rw [location,form_scaled,← mul_div_assoc,le_div_iff₀ hx'] at hl
  rw [location,form_scaled,← mul_div_assoc,div_lt_iff₀ hx'] at hu
  have h₁ : x ≤ (m:ℝ) := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < (P.h:ℝ))
    nlinarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ (P.h:ℝ) by linarith)]
  have h₂ : (m:ℝ) ≤ 2*x := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < (P.h:ℝ))
    nlinarith [mul_le_mul_of_nonneg_right hh hx'.le,Nat.cast_nonneg (α:=ℝ) P.r]
  have hm' : 0 ≤ m := by exact_mod_cast hx'.le.trans h₁
  have hm'' : (m.toNat:ℝ) = (m:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm'
  refine ⟨m.toNat,mem_Icc.mpr ⟨Nat.ceil_le.mpr (h₁.trans_eq hm''.symm),
    Nat.le_floor (hm''.le.trans h₂)⟩,?_⟩
  rwa [Int.toNat_of_nonneg hm']

theorem Patch.eq {P Q : Patch} (h₁ : P.p = Q.p) (h₂ : P.h = Q.h)
    (h₃ : P.r = Q.r) : P = Q := by
  cases P
  cases Q
  simp_all

theorem patch_list (p H : ℕ) : {P : Patch | P.p = p ∧ P.h ≤ H}.Finite := by
  apply Set.Finite.of_injOn (f:=fun P : Patch => (P.h,P.r)) _
    _ ((Set.finite_Iic H).prod (Set.finite_Iic H))
  · exact fun P hP => ⟨hP.2,P.offset.le.trans hP.2⟩
  intro P hP Q hQ he
  exact Patch.eq (hP.1.trans hQ.1.symm) (congrArg Prod.fst he) (congrArg Prod.snd he)

theorem patches (hc : 0 < c) (C : ℝ) :
    ∃ Ω : Finset Patch, ∀ (ι : Type) [Fintype ι] (u n : ι → ℤ) (x : ℝ),
      form u (scaled x n) ∈ Set.Icc c C → ∃! P : Patch, P ∈ Ω ∧ P.contains u x n := by
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes ⌈4/c⌉₊
  have hq : (4:ℝ)/c ≤ p := (Nat.le_ceil _).trans (Nat.cast_le.mpr hp)
  let H := ⌊(3/4)*(p:ℝ)*C⌋₊
  refine ⟨(patch_list p H).toFinset,?_⟩
  intro ι _ u n x hn
  let y := location p u (scaled x n)
  have hl : 2 ≤ y := by
    unfold y location
    linarith [(div_le_iff₀ hc).mp hq,mul_le_mul_of_nonneg_left hn.1 (Nat.cast_nonneg (α:=ℝ) p)]
  have hu : y ≤ (3/4)*(p:ℝ)*C := mul_le_mul_of_nonneg_left hn.2 (by positivity)
  let h := ⌊y⌋₊
  have hh : 2 ≤ h := Nat.le_floor (by simpa using hl : ((2:ℕ):ℝ) ≤ y)
  let _ : NeZero h := ⟨by omega⟩
  let P : Patch := ⟨p,h,slot p h u (reduce h n),hp',hh,ZMod.val_lt _⟩
  refine ⟨P,⟨(patch_list p H).mem_toFinset.mpr ⟨rfl,Nat.floor_mono hu⟩,
    ⟨Nat.floor_le (by linarith : 0 ≤ y),Nat.lt_floor_add_one y⟩,rfl⟩,?_⟩
  intro Q hQ
  have he := ((patch_list p H).mem_toFinset.mp hQ.1).1
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hQ.2
  rw [he] at h₁ h₂ h₃
  have h₄ : Q.h = h := ((Nat.floor_eq_iff (by linarith : 0 ≤ y)).mpr ⟨h₁,h₂⟩).symm
  have h₅ : Q.r = P.r := by rw [← h₃,h₄]
  have h₆ : Q.p = P.p := he
  have h₇ : Q.h = P.h := h₄
  exact Patch.eq h₆ h₇ h₅

end Directions

end
end AffineElliott
end
