module

public import Chowla.Law.Integral

/-! # Finite initial changes do not affect an ordinary cutoff -/
@[expose] public noncomputable section
open Finset Filter
namespace Chowla.Law
variable {f g : Obs} (u : Cut) (b : ℕ)

theorem I_eventually (h : ∀ᶠ X in atTop, ∀ n, f X n = g X n) :
    I u b f = I u b g := by
  have he : raw b f =ᶠ[(u.U : Filter ℕ)] raw b g := by
    filter_upwards [h.filter_mono u.large] with X hx
    exact congrArg (· / (X:ℝ)) (sum_congr rfl fun i _ => hx _)
  unfold I limUnder
  rw [Filter.map_congr he]

theorem I_eventually_le (hf : Bdd f) (hg : Bdd g)
    (h : ∀ᶠ X in atTop, ∀ n, f X n ≤ g X n) :
    I u b f ≤ I u b g := by
  apply le_of_tendsto_of_tendsto (tendsto_I u b hf) (tendsto_I u b hg)
  filter_upwards [h.filter_mono u.large] with X hx
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => hx _) (Nat.cast_nonneg _)

end Chowla.Law
