module

public import Chowla.Law.Residual
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Odd quantization for the exterior tests

Only competitors and finitely many tested sites are quantized. The
distinguished letter and the least-square objective keep their real values.
-/
@[expose] public noncomputable section
open Finset
namespace Chowla.Law

def lowerRound (δ x : ℝ) : ℝ :=
  (if x < 0 then (-1:ℝ) else 1) * (⌊|x|/δ⌋₊ * δ)

theorem lowerRound_neg (δ x : ℝ) : lowerRound δ (-x) = -lowerRound δ x := by
  unfold lowerRound
  rcases lt_trichotomy x 0 with h|h|h
  · simp [h,show ¬ -x < 0 by linarith]
  · simp [h]
  · simp [h, show ¬ x < 0 by linarith]

theorem lowerRound_bound {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |lowerRound δ x| ≤ |x| ∧ |x - lowerRound δ x| ≤ δ := by
  have h₁ := (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity : 0 ≤ |x|/δ))
  have h₂ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (|x|/δ))
  have h₃ : 0 ≤ (⌊|x|/δ⌋₊:ℝ)*δ := by positivity
  unfold lowerRound
  split
  next h =>
    rw [neg_one_mul, abs_neg, abs_of_nonneg h₃, sub_neg_eq_add,abs_le]
    rw [abs_of_neg h] at *
    exact ⟨h₁, by constructor <;> linarith⟩
  next h =>
    rw [one_mul,abs_of_nonneg h₃,abs_le]
    rw [abs_of_nonneg (le_of_not_gt h)] at *
    exact ⟨h₁, by constructor <;> linarith⟩

theorem Cut.rounded (u : Cut) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Obs, Query q ∧ UnitBound q ∧ ∀ X n, |u.y X n - q X n| ≤ δ := by
  let q : Obs := fun X n => lowerRound δ (u.y X n)
  refine ⟨q,⟨?_,?_⟩, fun X n => (lowerRound_bound hδ _).1.trans (u.unit X n),
    fun _ _ => (lowerRound_bound hδ _).2⟩
  · let I := range (⌊1/δ⌋₊+1)
    let S : Finset ℝ := {-1,1}
    refine ((S ×ˢ I).finite_toSet.image
      (fun v : ℝ × ℕ => v.1 * (v.2 * δ))).subset ?_
    rintro _ ⟨⟨X,n⟩,rfl⟩
    refine ⟨(if u.y X n < 0 then (-1:ℝ) else 1,⌊|u.y X n|/δ⌋₊),?_,rfl⟩
    refine mem_product.mpr ⟨by split <;> simp [S],mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
    exact Nat.floor_mono (div_le_div_of_nonneg_right (u.unit _ _) hδ.le)
  · intro d hd
    filter_upwards [u.scale d hd] with X hX n
    dsimp only [q]
    rw [hX n]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (abs_L_eq hd) with h|h
    · rw [h, one_mul, one_mul]
    · rw [h, neg_one_mul, neg_one_mul,lowerRound_neg]

theorem prod_approx {s : Finset ℕ} {x y : ℕ → ℝ} {δ : ℝ}
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) (he : ∀ i, |x i-y i| ≤ δ) :
    |(∏ i ∈ s, x i) - ∏ i ∈ s, y i| ≤ s.card * δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    have hs : |∏ j ∈ s, y j| ≤ 1 := by
      rw [abs_prod]; exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hy j)
    refine (abs_sub_le _ (x i * ∏ j ∈ s, y j) _).trans ?_
    rw [← mul_sub, ← sub_mul, abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (hx _)).trans ih)
      ((mul_le_of_le_one_right (abs_nonneg _) hs).trans (he _))

end Chowla.Law
