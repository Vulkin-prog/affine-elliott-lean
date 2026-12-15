/- Modified for complex arrays and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.Minimax.Source
public import Chowla.Ladder.Terminal

/-! # The terminal estimate required for native sources

The final ordinary-correlation application is replaced by the array
argument in this project. Only the common input is declared here.
-/

@[expose] public section
set_option autoImplicit false
namespace Chowla.Minimax
open Direct Wave Real

def TerminalBound : Prop :=
  ∀ (s : ℕ) (q : ℝ) (A : Source),
    1 ≤ s → 0 ≤ q → NativeSource s q A → Ladder.Marked A.system

end Chowla.Minimax
