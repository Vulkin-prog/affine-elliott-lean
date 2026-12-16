/- Modified for complex arrays, flexible growth and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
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

/-- A second loss parameter. The default is the one used by the original
descent. The bound on every fixed power admits a diagonal argument. -/
class Pace where
  size : ℝ → ℝ
  major : ∀ x, log (R x) ≤ size x
  slow : ∀ n : ℕ, ∀ᶠ x in atTop, size x ^ n < R x

instance (priority := low) basePace : Pace where
  size x := log (R x)
  major _ := le_rfl
  slow n := by
    filter_upwards [rate_lt_exp n (by norm_num : (0:ℝ) < 1)] with x hx
    simpa using exp_lt_exp.mp hx

section

set_option linter.concreteInstances false
variable [Pace]

def tempo (x : ℝ) := Pace.size x

theorem tempo_large : Tendsto tempo atTop atTop :=
  tendsto_atTop_mono (fun x => Pace.major x) tendsto_log_R

def boost (x : ℝ) (k : ℕ) := exp ((tempo x)^k)

variable {x : ℝ} {k m : ℕ}

@[simp] theorem boost_pos (x : ℝ) (k : ℕ) : 0 < boost x k := exp_pos _

theorem boost_first (hx : 0 < R x) : R x ≤ boost x 1 := by
  rw [boost,pow_one]
  exact (log_le_iff_le_exp hx).mp (Pace.major x)

theorem boost_ge_one (hx : 1 ≤ R x) (k : ℕ) : 1 ≤ boost x k :=
  Real.one_le_exp_iff.mpr (pow_nonneg ((Real.log_nonneg hx).trans (Pace.major x)) _)

theorem boost_mono (hx : 1 ≤ tempo x) (hm : k ≤ m) :
    boost x k ≤ boost x m :=
  exp_le_exp.mpr (pow_le_pow_right₀ hx hm)

theorem boost_pow {A : ℝ} (ha : A ≤ tempo x) (hx : 0 ≤ tempo x) (k : ℕ) :
    boost x k ^ A ≤ boost x (k+1) := by
  rw [boost, boost, ← exp_mul, exp_le_exp, pow_succ]
  exact mul_le_mul_of_nonneg_left ha (pow_nonneg hx _)


theorem boost_nat_pow {A : ℕ} (ha : (A:ℝ) ≤ tempo x)
    (hx : 0 ≤ tempo x) (k : ℕ) :
    boost x k ^ A ≤ boost x (k+1) := by
  rw [← Real.rpow_natCast]
  exact boost_pow ha hx k

theorem boost_max_mul (hx : 2 ≤ tempo x) (a b : ℕ) :
    boost x a * boost x b ≤ boost x (max a b + 1) := by
  have hx' : 1 ≤ tempo x := by linarith
  have h₁ := boost_mono hx' (le_max_left a b)
  have h₂ := boost_mono hx' (le_max_right a b)
  refine (mul_le_mul h₁ h₂ (boost_pos ..).le (boost_pos ..).le).trans ?_
  rw [← sq]
  exact boost_nat_pow (by simpa using hx) (by linarith) _

theorem boost_lt_exp (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, boost x k < exp (a*R x) := by
  filter_upwards [Pace.slow (k+1), tempo_large.eventually_ge_atTop (1/a)] with x hx ht
  change tempo x ^ (k+1) < R x at hx
  have h₀ := (by positivity : 0 < 1/a).trans_le ht
  rw [div_le_iff₀ ha] at ht
  apply exp_lt_exp.mpr
  rw [pow_succ] at hx
  linarith only [mul_lt_mul_of_pos_left hx ha,
    mul_le_mul_of_nonneg_left ht (pow_nonneg h₀.le k)]

theorem boost_atTop (k : ℕ) (hk : 0 < k) :
    Tendsto (fun x => boost x k) atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop hk.ne').comp tempo_large)

theorem boost_comp (k m : ℕ) :
    ∀ᶠ x : ℝ in atTop, (log (boost x k) + m)^m ≤ log (boost x ((k+1)*m)) := by
  filter_upwards [tempo_large.eventually_ge_atTop ((m:ℝ)+1)] with x hx
  simp only [boost,Real.log_exp,pow_mul,pow_succ]
  have hl : 1 ≤ tempo x := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hl' : 0 ≤ tempo x := by linarith
  exact pow_le_pow_left₀ (by positivity)
    (by nlinarith [one_le_pow₀ (n:=k) hl]) _

theorem tempo_tendsto : Tendsto (fun D => tempo D.x) (scenes a b B C j) atTop :=
  tempo_large.comp large_x

theorem boost_tendsto {k : ℕ} (hk : 0 < k) :
    Tendsto (fun D => boost D.x k) (scenes a b B C j) atTop :=
  (boost_atTop k hk).comp large_x

theorem boost_lt_P (ha : 0 < a) (k : ℕ) :
    ∀ᶠ D in scenes a b B C j, boost D.x k < D.P := by
  filter_upwards [large_x.eventually (boost_lt_exp k ha), lower_exp] with D h h'
  exact h.trans_le h'

end

end Chowla.Terminal
