/- Modified for complex arrays and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.Mellin.Archimedean
public import Chowla.Archimedean.Transfer
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exclusion of a common Archimedean frequency -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph


variable {a b B C : ℝ} {j : ℕ}

theorem archimedean (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (ha : 0 < a) (hb : 100 ≤ b) (k : ℕ) :
    ∀ᶠ D in scenes a b B C j, D.Archimedean k :=
  archimedean_of_target ha hb (Mellin.eventually_target hGRH ℕ k |B| (Nat.cast_nonneg _) j (k+2))

end Chowla.Terminal
