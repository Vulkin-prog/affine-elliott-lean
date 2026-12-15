module

public import Chowla.Waves.Across
public import Mathlib.Tactic.Linarith

/-! # Ordinary prefixes from dyadic control for a triangular array

A finite descent stops at a small fixed fraction of the actual stage.
The trivial bound on that last interval costs arbitrarily little in the law.
-/
@[expose] public noncomputable section
open Filter Finset
namespace Chowla.Wave
open Law

theorem prefix_upper {g : ℕ → ℝ} {C K a : ℝ} {B : ℕ}
    (hc : 0 ≤ C) (hk : 0 ≤ K) (ha : 1 ≤ a) (hC : ∀ n, g n ≤ C)
    (h : ∀ X : ℕ, a ≤ X → X ≤ B → ∀ M : ℕ, 2*X ≤ M → M ≤ 2*X+1 →
      (∑ x ∈ Ico X M, g x) ≤ K*X) :
    ∀ M : ℕ, M ≤ B → (∑ x ∈ range M, g x) ≤ 4*a*C + K*M := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro hm
    let X := M/2
    have h₀ : 2*X ≤ M := by unfold X; omega
    have h₁ : M ≤ 2*X+1 := by unfold X; omega
    by_cases he : a ≤ X
    · have hx : 1 ≤ X := by exact_mod_cast ha.trans he
      have h₃ := ih X (by omega) (by omega)
      have h₂ := h X he (by omega) M h₀ h₁
      have h₄ : 2*(X:ℝ) ≤ M := by exact_mod_cast h₀
      rw [← sum_range_add_sum_Ico g (show X ≤ M by omega)]
      linarith only [h₃,h₂,mul_le_mul_of_nonneg_left h₄ hk]
    · have h₃ : (M:ℝ) ≤ 2*X+1 := by exact_mod_cast h₁
      refine le_add_of_le_of_nonneg ((sum_le_sum fun n _ => hC n).trans ?_) (by positivity)
      rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) hc

theorem I_of_upper_half (u : Cut) (b : ℕ) (G : Obs) (hG : Bdd G)
    {K : ℝ} (hk : 0 ≤ K)
    (h : Across fun N Y => ∀ X : ℕ, Y = X → ∀ M : ℕ, 2*X ≤ M → M ≤ 2*X+1 →
      (∑ x ∈ Ico X M, G N (x+1)) ≤ K*X) :
    I u b G ≤ K*b := by
  have hlim := tendsto_I u b hG
  obtain ⟨C,hC⟩ := hG
  have hc := (abs_nonneg _).trans (hC 0 0)
  apply le_of_forall_pos_le_add
  intro ε hε
  let a := ε / (4*C+1)
  have ha : 0 < a := by unfold a; positivity
  have hε' : a * (4*C+1) = ε := div_mul_cancel₀ _ (by positivity)
  have hb : 0 < (b:ℝ)+1 := by positivity
  apply le_of_tendsto hlim
  apply Eventually.filter_mono u.large
  filter_upwards [h _ _ ha hb, (tendsto_natCast_atTop_atTop.const_mul_atTop ha).eventually_ge_atTop 1,
    eventually_gt_atTop 0] with N hN haN hn
  have h₀ := prefix_upper (B := b*N) hc hk haN
    (fun n => (le_abs_self _).trans (hC N (n+1))) (by
      intro X hx hx'
      have ht : (X:ℝ) ≤ (b:ℝ)*N := by exact_mod_cast hx'
      exact hN X hx (ht.trans (by nlinarith)) X rfl) (b*N) le_rfl
  unfold raw
  rw [div_le_iff₀ (by positivity : (0:ℝ) < N)]
  refine h₀.trans ?_
  rw [Nat.cast_mul]
  have hh : 4*a*C ≤ ε := by linarith only [ha,hε']
  change 4*(a*N)*C + _ ≤ _
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) N)]

end Chowla.Wave
