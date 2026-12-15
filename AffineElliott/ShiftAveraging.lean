module

public import Chowla.LinearForms.Integer

/-! # An extra variable for a short translation average -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open OAI.Erdos3 Chowla.LinearForms
open scoped BigOperators
variable {V G J : Type} [AddCommGroup V] [Fintype V] [AddCommGroup G] [Fintype G] [Fintype J]

theorem invariant_sum [Nonempty J] (L : V → G) (f : G → ℂ)
    (T : J → G →+ V) (B : J → V → ℂ)
    (hL : ∀ j x h, L (x + T j h) = L x + h)
    (hB : ∀ j x, ‖B j x‖ ≤ 1)
    (hi : ∀ j x h, B j (x + T j h) = B j x) :
    ‖∑ x, f (L x) * ∏ j, B j x‖ ≤ Fintype.card V * gowersNorm (Fintype.card J) f := by
  let e := Fintype.equivFin J
  have h := invariant_bound (G:=G) (V:=V) (k:=Fintype.card J) Fintype.card_pos L f
    (T ∘ e.symm) (B ∘ e.symm) (fun j => hL _) (fun j => hB _) (fun j => hi _)
  have he (x : V) : (∏ j, (B ∘ e.symm) j x) = ∏ j, B j x :=
    Fintype.prod_equiv e.symm _ _ (fun _ => rfl)
  simp only [he] at h
  rw [Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast,
    div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),mul_comm] at h
  exact h

/-- This bound makes no smoothness or Fourier assumptions on the
translated factor D. Only the later removal of the average uses regularity. -/
theorem shift_sum (L : V → G) (f : G → ℂ) (D : V → ℂ) (S : Finset G)
    (u : G →+ V) (T : J → G →+ V) (B : J → V → ℂ)
    (hu : ∀ x h, L (x+u h) = L x + h)
    (hL : ∀ j x h, L (x + T j h) = L x + h)
    (hd : ∀ x, ‖D x‖ ≤ 1)
    (hB : ∀ j x, ‖B j x‖ ≤ 1)
    (hi : ∀ j x h, B j (x + T j h) = B j x) :
    ‖∑ t ∈ S, ∑ x, D (x+u t) * (f (L x) * ∏ j, B j x)‖ ≤
      Fintype.card V * (Fintype.card G : ℝ) * gowersNorm (Fintype.card J+2) f := by
  let R : Option (Option J) → G →+ V × G
    | none => u.prod (-AddMonoidHom.id G)
    | some none => u.prod 0
    | some (some j) => (T j).prod 0
  let A : Option (Option J) → V × G → ℂ
    | none, x => D (x.1 + u x.2)
    | some none, x => if x.2 ∈ S then 1 else 0
    | some (some j), x => B j x.1
  have hl (j : Option (Option J)) (x : V × G) (h : G) :
      L (x + R j h).1 = L x.1 + h := by
    rcases j with _|(_|j)
    · exact hu _ _
    · exact hu _ _
    exact hL j _ _
  have hb (j) (x) : ‖A j x‖ ≤ 1 := by
    rcases j with _|(_|j)
    · exact hd _
    · simp only [A]
      split <;> simp
    exact hB _ _
  have hj (j x h) : A j (x + R j h) = A j x := by
    rcases j with _|(_|j)
    · change D (x.1 + u h + u (x.2 + -h)) = D (x.1 + u x.2)
      rw [map_add,map_neg]
      congr 1
      abel
    · change (if x.2+0 ∈ S then (1:ℂ) else 0) = _
      simp [A]
    exact hi j _ _
  have hh := invariant_sum (fun x : V × G => L x.1) f R A hl hb hj
  rw [Fintype.card_prod,Nat.cast_mul,Fintype.card_option,Fintype.card_option] at hh
  apply le_trans (le_of_eq ?_) hh
  congr 1
  rw [Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← univ_inter S,← sum_ite_mem]
  apply sum_congr rfl
  intro t _
  rw [Fintype.prod_option,Fintype.prod_option]
  simp only [A]
  split <;> ring

end Directions

end
end AffineElliott
end
