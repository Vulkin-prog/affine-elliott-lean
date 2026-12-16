/- Modified for complex arrays, flexible growth and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.MarkedGraph.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Rescaling the threshold on each terminal edge -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal
set_option linter.concreteInstances false
variable [Chowla.Terminal.Pace]

open Levels Ladder Law MarkedGraph Real


variable {a b B C : ℝ} {j : ℕ} {D : Scene}


theorem rate_width (hb : 0 < b) (k : ℕ) :
    ∀ᶠ D in scenes a b B C j, boost D.x k ≤ MarkedGraph.width D.h D.Q := by
  filter_upwards [window, rate_lt_Q hb k] with D hw ht
  have hq := hw.1.Q_pos
  refine (le_div_iff₀ hq).mpr ?_
  exact (mul_le_mul_of_nonneg_right ht.le hq.le).trans
    ((sq (D.Q:ℝ)).symm.le.trans
      ((pow_le_pow_right₀ (by linarith only [hw.1.Q_two] : 1 ≤ (D.Q:ℝ))
        (by decide : 2 ≤ 20)).trans hw.1.long))

/-- The cofactor width dominates all of the comparison losses. -/
theorem comparison_budget (hb : 0 < b) (A k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j,
      2 ≤ log (boost D.x k) ∧ exp (-log (boost D.x k)) ≤ 1/boost D.x k ∧
      exp ((log (boost D.x k)+A)^A) ≤ MarkedGraph.width D.h D.Q ∧
      (log (boost D.x k)+A)^A ≤ log (boost D.x ((k+1)*A)) := by
  filter_upwards [tempo_tendsto.eventually_ge_atTop 2, large_x.eventually (boost_comp k A),
    rate_width hb ((k+1)*A)] with D hr hc hw
  refine ⟨?_,?_,?_,hc⟩
  · rw [boost,Real.log_exp]
    exact hr.trans (le_self_pow₀ (by linarith only [hr]) (by omega))
  · rw [Real.exp_neg,Real.exp_log (boost_pos ..),one_div]
  · exact (Real.exp_le_exp.mpr hc).trans ((Real.exp_log (boost_pos ..)).le.trans hw)

end Chowla.Terminal
