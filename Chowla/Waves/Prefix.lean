/- Modified for complex arrays and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.Waves.Moving
public import Chowla.Law.Jensen
public import Chowla.Law.Band
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Marked signals at the detection scale -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
set_option linter.concreteInstances false

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise


open Law

/-- The arithmetic weight used at the detection scale. -/
def weighted [σ₀ : Signal] (P : ℕ) : Word := fun n => ↑(markMean P 0 n) * signalAt n

end Chowla.Wave
