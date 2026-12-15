module

/- Adapted to Lean 4.37.0-rc2 from the OpenAI math release 0a7d702b.
   See the accompanying provenance record for upstream sources and authors. -/
public import Mathlib.Algebra.Notation.Support

set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public section

namespace Erdos970

namespace Function

variable {α : Type*} [Zero α]

theorem support_id : _root_.Function.support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : _root_.Function.support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function

end Erdos970
