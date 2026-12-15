/- Modified for complex arrays and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.Levels.Final

/-! # Analytic interfaces for one change of length

The first estimate below is exactly the single-step form of §A.5.
The two-band comparison uses Harmonic.Removes from the other side.
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
set_option linter.concreteInstances false

@[expose] public section
noncomputable section

namespace Chowla.Ladder

open Levels Levels.Harmonic Levels.Band

/-- Single-step raising, including its three errors. -/
def Raised (W : Waves) (P : Finset ℕ) (X Y : ℝ) (h N : ℕ) (ξ z : ℝ) : Prop :=
  ∀ {r k : ℝ} {a : Word}, 1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) →
    InWindow X r a → W.Aligned h k a → ∀ [_σ : Signal],
    ∃ c : Word, InWindow Y (r + 2 * ξ) c ∧ W.Aligned N (2*k) c ∧
      |size c ^ 2 - size (U P a) ^ 2| +
      ‖ip a (U P c) - ((size (U P a) ^ 2 : ℝ) : ℂ)‖ +
      max 0 (size (U P c) ^ 2 - size (U P a) ^ 2) ≤ Real.exp (-z / 2)

/-- Uniform harmonic norm bound on sets of multiplicative diameter 256. -/
def NormBound (f : Word) : Prop :=
  ∀ S : Finset ℕ, Window S 256 → ∑ n ∈ S, ‖f n‖ ^ 2 / (n:ℝ) ≤ 100

/-- Reusing the single-step statement at the fixed final levels. -/
theorem raising_of_raised [σ₀ : Signal] {W : Waves} {P : Finset ℕ} {J H B : ℕ} {Z δ z : ℝ}
    (h : ∀ j : ℕ, j+1 < J →
      Raised W P (Z * (B:ℝ)^j) (Z * (B:ℝ)^(j+1)) (H * B^j) (H * B^(j+1)) (δ^10) z) :
    Raising W P J H B Z δ z := by
  intro j hj r k a hr hr₁ hk hk₁ ha hw
  exact h j hj hr hr₁ hk hk₁ ha hw (_σ := σ₀)

end Chowla.Ladder
