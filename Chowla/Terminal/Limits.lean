/- Modified for complex arrays and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.Terminal.Locations
public import Chowla.Terminal.Rate
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform parameters for the marked estimate -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph


open Real

/-- The dyadic scale tends to infinity with fixed prime exponents and
a fixed number of slots. All other parameters are uniform. -/
def scenes (a b B C : ℝ) (j : ℕ) : Filter Scene :=
  comap (fun D : Scene => (⟨D.sig,D.x⟩ : Spot)) arrays ⊓ 𝓟 {D | D.Window a b B C ∧ D.j = j}

variable {a b B C : ℝ} {j : ℕ}

theorem along_iff {p : Scene → Prop} :
    (∀ᶠ D in scenes a b B C j, p D) ↔
      ∀ᶠ d in arrays, ∀ P Q h S, TerminalWindow d.x P Q h S a b B C →
        p ⟨d.sig,d.x,P,Q,h,S,j⟩ := by
  rw [scenes, eventually_inf_principal, eventually_comap]
  constructor
  · intro h
    filter_upwards [h] with x hx
    intro P Q H S h'
    exact hx ⟨x.sig,x.x,P,Q,H,S,j⟩ rfl ⟨h',rfl⟩
  intro h
  filter_upwards [h] with x hx
  rintro ⟨s,y,P,Q,H,S,i⟩ he ⟨hw,hj⟩
  change (⟨s,y⟩ : Spot) = x at he
  change i = j at hj
  subst x i
  exact hx P Q H S hw

theorem window : ∀ᶠ D in scenes a b B C j, D.Window a b B C ∧ D.j = j :=
  along_iff.mpr (Eventually.of_forall fun _ _ _ _ _ h => ⟨h,rfl⟩)

theorem large_spot :
    Tendsto (fun D => (⟨D.sig,D.x⟩ : Spot)) (scenes a b B C j) arrays :=
  tendsto_comap.mono_left inf_le_left

theorem large_x : Tendsto Scene.x (scenes a b B C j) atTop :=
  base_large.comp large_spot

theorem rad_tendsto : Tendsto (fun D => R D.x) (scenes a b B C j) atTop :=
  Ladder.R_tendsto.comp large_x

theorem log_rad_tendsto : Tendsto (fun D => log (R D.x)) (scenes a b B C j) atTop :=
  tendsto_log_R.comp large_x

theorem rate_tendsto {k : ℕ} (hk : 0 < k) :
    Tendsto (fun D => rate D.x k) (scenes a b B C j) atTop :=
  (rate_atTop k hk).comp large_x

theorem X_tendsto : Tendsto (fun D => (D.X:ℝ)) (scenes a b B C j) atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_ceil _) large_x

theorem lower_exp :
    ∀ᶠ D in scenes a b B C j, exp (a*R D.x) ≤ D.P := by
  filter_upwards [window] with D hw
  have h := hw.1
  exact (Real.exp_le_exp.mpr h.lowerP).trans_eq
    (Real.exp_log (by exact_mod_cast (show 0 < D.P by linarith [h.posP])))

theorem rate_lt_P (ha : 0 < a) (k : ℕ) :
    ∀ᶠ D in scenes a b B C j, rate D.x k < D.P := by
  filter_upwards [large_x.eventually (rate_lt_exp k ha), lower_exp (a:=a)] with D h h'
  exact h.trans_le h'
