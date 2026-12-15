/- Modified for complex arrays and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.Levels.Marks
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! # Tests of the marked sequence on disjoint integer intervals -/

set_option linter.concreteInstances false

@[expose] public noncomputable section
open Finset
open scoped ComplexConjugate
namespace Chowla.Mellin

variable [σ₀ : Chowla.Signal]
/-- The marked array at this stage. -/
def tagged (S T : Finset ℕ) (j n : ℕ) : ℂ :=
  signalAt n * (Levels.Band.ν S j n : ℂ) * (Levels.Band.mark T n : ℂ)

/-- Any family of disjoint subintervals in the observation window. -/
structure Windows {ι : Type*} (A : Finset ι) (B : ι → Finset ℕ) (X : ℝ) : Prop where
  disjoint : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (B i) (B j)
  convex : ∀ i ∈ A, (B i : Set ℕ).OrdConnected
  bounds : ∀ i ∈ A, ∀ n ∈ B i, X ≤ (n:ℝ) ∧ (n:ℝ) ≤ 3*X

/-- Estimate on all intervals and all characters at a given ambient scale. -/
def CharBound (ι : Type*) (S T : Finset ℕ) (j : ℕ) (X Q K τ E : ℝ) : Prop :=
  ∀ (A : Finset ι) (B : ι → Finset ℕ), Windows A B X → A.card * Q^5 ≤ X →
    ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ K → ∀ χ : DirichletCharacter ℂ q,
      (∑ i ∈ A, ‖∑ n ∈ B i, tagged S T j n * χ n *
        (n:ℂ)^((τ:ℂ)*Complex.I)‖) ≤ X*E

end Chowla.Mellin
