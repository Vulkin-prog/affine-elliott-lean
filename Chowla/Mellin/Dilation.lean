module

public import Chowla.Ladder.Array
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Dilation by products of controlled primes -/
set_option linter.concreteInstances false

@[expose] public noncomputable section
open Finset Real
namespace Chowla

variable [σ₀ : Signal]

/-- Existence of a common scalar on every multiple. No choice of its
representation by prime factors is made. -/
def Dilates (d : ℕ) : Prop :=
  ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ n, signalAt (d*n) = w * signalAt n

theorem dilates_one : Dilates 1 :=
  ⟨1, norm_one, fun _ => by simp⟩

theorem Dilates.mul {a b : ℕ} (ha : Dilates a) (hb : Dilates b) : Dilates (a*b) := by
  obtain ⟨u,hu,ha⟩ := ha
  obtain ⟨v,hv,hb⟩ := hb
  exact ⟨u*v, by rw [norm_mul,hu,hv,one_mul],
    fun n => by rw [Nat.mul_assoc, ha, hb, mul_assoc]⟩

theorem Acts.prod {P : Finset ℕ} (h : Acts P) {α : Type*} (I : Finset α)
    (v : α → ↥P) : Dilates (∏ i ∈ I, (v i : ℕ)) :=
  prod_induction _ Dilates (fun _ _ => Dilates.mul) dilates_one
    (fun i _ => ⟨rot (v i), norm_rot _, h _ (v i).property⟩)

theorem Ladder.TestsAt.dilates {A : ℕ} {X : ℝ} (h : Ladder.TestsAt A X)
    (d : ℕ) (hd : 0 < d) (hl : log d ≤ A * Ladder.R X) : Dilates d := by
  induction d using Nat.recOnMul with
  | zero => omega
  | one => exact dilates_one
  | prime p hp => exact ⟨rot p,norm_rot _,h.acts p hp hl⟩
  | mul a b ha hb =>
    have ha' := Nat.pos_of_mul_pos_right hd
    have hb' := Nat.pos_of_mul_pos_left hd
    exact (ha ha' ((log_le_log (by positivity)
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hb'))).trans hl)).mul
        (hb hb' ((log_le_log (by positivity)
          (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ ha'))).trans hl))

end Chowla
