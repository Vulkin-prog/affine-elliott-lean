/- Modified for complex arrays and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.Ladder.Array
public import Chowla.Law.Band

/-! # Terminal ranges including the squared logarithmic length exponent

Only one dyadic interval of starts, a fixed number J of ordered
prime factors and a saving of one factor of log log x are required.
-/

@[expose] public section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

structure TerminalWindow (x : ℝ) (P Q h : ℕ) (S : Finset ℕ)
    (a B₀ B C₁ : ℝ) : Prop where
  large : 1 < x
  scale : 1 ≤ R x
  posP : 2 ≤ P
  posQ : 2 ≤ Q
  lowerP : a * R x ≤ Real.log P
  upperP : Real.log P ≤ 2 * R x
  lowerQ : B₀ * R x ≤ Real.log Q
  upperQ : Real.log Q ≤ B * R x
  length : Q^20 ≤ h
  upper : Real.log h ≤ C₁ * (R x)^2
  primes : S ⊆ Law.primes P
  massP : 1/(R x)^5 ≤ mass S
  massQ : 1/(R x)^5 ≤ mass (Law.primes Q)

/-- A single local estimate on the starts in [x,2x). -/
def OnDyadic (W : Waves) (f : Word) (x : ℝ) (h : ℕ) : Prop :=
  ∃ M : ℕ → ℝ, (∀ u ∈ points x (2*x), 0 ≤ M u) ∧
    (∀ u ∈ points x (2*x), Sliding.Envelope W f u h (M u)) ∧
    ∑ u ∈ points x (2*x), M u ≤ x * h * (1/R x)

/-- The upper exponent for the length may depend on J. -/
def Marked (W : Waves) : Prop :=
  ∃ B₀ : ℝ, 2 ≤ B₀ ∧ ∀ a B : ℝ, 0 < a → B₀ ≤ B →
    ∀ᶠ J : ℕ in atTop, ∀ C₁ : ℝ, 0 < C₁ →
      ∀ᶠ d in arrays, ∀ (P Q h : ℕ) (S : Finset ℕ),
        TerminalWindow d.x P Q h S a B₀ B C₁ →
        OnDyadic W (fun n => (@F d.sig S (mark (Law.primes Q)) J n : ℂ)) d.x h

end Chowla.Ladder
