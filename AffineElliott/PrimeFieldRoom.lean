module

public import AffineElliott.DirectionBounds

/-! # Uniformly sized fields for one distinguished patch -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open OAI.Erdos3 Chowla.LinearForms
variable {ι J : Type} [Fintype ι] [Fintype J] {q H : ℕ} {B x : ℝ}
    {u w : ι → ℤ} {v d : J → ι → ℤ} {g : J → ℤ → ℂ} {f : (ι → ℤ) → ℂ}

structure Room (P : Patch) (u w : ι → ℤ) (v d : J → ι → ℤ) (x B : ℝ) (q : ℕ) : Prop where
  dyad : 8*x < q
  box : 2*B*x < q
  dilation : P.p < q
  step : P.h < q
  first : 2*|u ⬝ᵥ w| < (q:ℤ)
  shifts : ∀ j, 2*|u ⬝ᵥ d j| < (q:ℤ)
  others : ∀ j, 2*(size (v j) * B)*x < q

theorem field_room (P : Patch) (u w : ι → ℤ) (v d : J → ι → ℤ) (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ∃ q : ℕ, q.Prime ∧ (q:ℝ) ≤ C*x ∧ Room P u w v d x B q := by
  obtain ⟨D,hD,hd⟩ := dominate (fun j => 2*|((u ⬝ᵥ d j:ℤ):ℝ)|)
  obtain ⟨E,hE,he⟩ := dominate (fun j => 2*(size (v j) * B))
  let A : ℝ := 8 + 2*|B| + P.p + P.h + 2*|((u ⬝ᵥ w:ℤ):ℝ)| + D + E
  have h₀ : 8 ≤ A := by
    unfold A
    linarith [abs_nonneg B,abs_nonneg ((u ⬝ᵥ w:ℤ):ℝ),Nat.cast_nonneg (α:=ℝ) P.p,
      Nat.cast_nonneg (α:=ℝ) P.h]
  have hA : 1 ≤ A := by linarith
  refine ⟨2*A+2,by linarith,?_⟩
  intro x hx
  obtain ⟨q,hq,hq',hq''⟩ := prime_size A hA hx
  have hl := (le_mul_of_one_le_right (zero_le_one.trans hA) hx).trans_lt hq'
  have hd' : D ≤ A := by
    unfold A
    linarith [abs_nonneg B,abs_nonneg ((u ⬝ᵥ w:ℤ):ℝ),
      Nat.cast_nonneg (α:=ℝ) P.p,Nat.cast_nonneg (α:=ℝ) P.h]
  have he' : E ≤ A := by
    unfold A
    linarith [abs_nonneg B,abs_nonneg ((u ⬝ᵥ w:ℤ):ℝ),
      Nat.cast_nonneg (α:=ℝ) P.p,Nat.cast_nonneg (α:=ℝ) P.h]
  have h₁ : (P.p:ℝ) < q := by
    unfold A at hl
    linarith [abs_nonneg B,abs_nonneg ((u ⬝ᵥ w:ℤ):ℝ),Nat.cast_nonneg (α:=ℝ) P.h]
  have h₂ : (P.h:ℝ) < q := by
    unfold A at hl
    linarith [abs_nonneg B,abs_nonneg ((u ⬝ᵥ w:ℤ):ℝ),Nat.cast_nonneg (α:=ℝ) P.p]
  have h₃ : 2*|((u ⬝ᵥ w:ℤ):ℝ)| < q := by
    unfold A at hl
    linarith [abs_nonneg B,Nat.cast_nonneg (α:=ℝ) P.p,Nat.cast_nonneg (α:=ℝ) P.h]
  have h₄ : 2*B ≤ A := by
    unfold A
    linarith [le_abs_self B,abs_nonneg ((u ⬝ᵥ w:ℤ):ℝ),Nat.cast_nonneg (α:=ℝ) P.p,
      Nat.cast_nonneg (α:=ℝ) P.h]
  have hx' := zero_le_one.trans hx
  refine ⟨q,hq,hq'',(mul_le_mul_of_nonneg_right h₀ hx').trans_lt hq',
    (mul_le_mul_of_nonneg_right h₄ hx').trans_lt hq',Nat.cast_lt.mp h₁,Nat.cast_lt.mp h₂,
    by exact_mod_cast h₃,fun j => ?_,fun j =>
      (mul_le_mul_of_nonneg_right ((he j).trans he') hx').trans_lt hq'⟩
  exact_mod_cast ((hd j).trans hd').trans_lt hl

def index (P : Patch) (n : ℤ) := ((P.p*n - P.r) / P.h).toNat

def OnPatch (P : Patch) (u : ι → ℤ) (x : ℝ) (f : (ι → ℤ) → ℂ) :=
  ∀ p, f p ≠ 0 → ∃ m ∈ closedDyad x, (P.p:ℤ)*(u ⬝ᵥ p) = P.h*m+P.r

theorem index_eq {P : Patch} {n : ℤ} {m : ℕ} (he : (P.p:ℤ)*n = P.h*m+P.r) :
    index P n = m := by
  rw [index,he,add_sub_cancel_right,Int.mul_ediv_cancel_left _ (by exact_mod_cast P.pos.ne' :
    (P.h:ℤ) ≠ 0),Int.toNat_natCast]

variable [Fact q.Prime]

def slopeMod (P : Patch) (q : ℕ) [Fact q.Prime] := (P.p : ZMod q) / P.h

def shiftMod (P : Patch) (q : ℕ) [Fact q.Prime] (x : ℝ) :=
  -((P.r : ZMod q) / P.h) - ⌈x⌉₊

omit [Fintype J] in
theorem Room.slope_ne {P : Patch} (h : Room P u w v d x B q) : slopeMod P q ≠ 0 := by
  apply div_ne_zero
  · exact fun he => h.dilation.not_ge (Nat.le_of_dvd P.prime.pos
      ((ZMod.natCast_eq_zero_iff ..).mp he))
  exact fun he => h.step.not_ge (Nat.le_of_dvd P.pos ((ZMod.natCast_eq_zero_iff ..).mp he))

theorem Room.lift {P : Patch} (h : Room P u w v d x B q) (hx : 4 ≤ x) (hf : Confined x B f)
    (hp : OnPatch P u x f) (U : ℕ → ℂ) (g : J → ℤ → ℂ) (p : ι → ℤ) :
    f p * (liftBlock q x U (slopeMod P q * (reduce q u ⬝ᵥ reduce q p) + shiftMod P q x) *
      liftedProduct q v g (reduce q p)) =
    f p * (U (index P (u ⬝ᵥ p)) * ∏ j, g j (v j ⬝ᵥ p)) := by
  by_cases he : f p = 0
  · rw [he,zero_mul,zero_mul]
  obtain ⟨m,hm,hm'⟩ := hp p he
  have h₀ : (P.h:ZMod q) ≠ 0 := fun he => h.step.not_ge
    (Nat.le_of_dvd P.pos ((ZMod.natCast_eq_zero_iff ..).mp he))
  have heq : slopeMod P q * (reduce q u ⬝ᵥ reduce q p) + shiftMod P q x =
      (m:ZMod q) - ⌈x⌉₊ := by
    have h₁ := congrArg (fun z : ℤ => (z:ZMod q)) hm'
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast] at h₁
    rw [slopeMod,reduce_dot,shiftMod,div_mul_eq_mul_div,h₁,add_div,mul_div_cancel_left₀ _ h₀]
    ring
  rw [heq,liftBlock_eval hx h.dyad U hm,index_eq hm']
  congr 2
  unfold liftedProduct
  apply prod_congr rfl
  intro j _
  rw [reduce_dot,(centered_of_small (large_dot (v j) p (by linarith) (hf p he)
    (h.others j))).val]

end Directions

end
end AffineElliott
end
