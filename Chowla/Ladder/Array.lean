module

public import Chowla.Terminal.Rate
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.Linarith

/-! # Arrays with uniform local control of twisted means

The signal is fixed within each argument but may vary with the outer
scale. This filter records joint uniformity without requiring coherence
between signals at different scales. -/

set_option linter.concreteInstances false

@[expose] public noncomputable section
open Filter Finset Real
namespace Chowla.Ladder

/-- The outer parameter for the array and the reference scale. -/
structure Spot where
  sig : Signal
  x : ℝ

/-- Test one signal at one base. Frequencies range up to any fixed power
of the base. The savings required at a fixed index are subpowers of log x. -/
structure TestsAt [σ₀ : Signal] (A : ℕ) (x : ℝ) : Prop where
  acts : ∀ p : ℕ, p.Prime → log p ≤ A * R x → ∀ n, signalAt (p*n) = rot p * signalAt n
  twist : ∀ (k : ℕ), k ≤ A → ∀ q : ℕ, [NeZero q] → log q ≤ A * R x →
    ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ x^A →
    ∀ y : ℝ, 0 < y → |log y - log x| ≤ A * R x →
    ‖∑ n ∈ Ioc 0 ⌊y⌋₊, signalAt n * χ n * (n:ℂ)^((t:ℂ)*Complex.I)‖ *
      Terminal.rate x k ≤ y

/-- Uniformity in a range of log-lengths around the reference scale. -/
def Zone (A : ℕ) (d : Spot) : Prop :=
  ∀ x : ℝ, 1 < x → 0 ≤ R x → |log x - log d.x| ≤ A * R d.x → @TestsAt d.sig A x

/-- We take finite intersections of these conditions, so there is no
monotonicity requirement for the tests at small values of x. -/
def Budget (A : ℕ) (d : Spot) : Prop :=
  A ≤ d.x ∧ ∀ a ≤ A, Zone a d

theorem Budget.weaken {A B : ℕ} {d : Spot} (h : Budget A d) (hab : B ≤ A) :
    Budget B d := ⟨(Nat.cast_le.mpr hab).trans h.1,fun a ha => h.2 a (ha.trans hab)⟩

/-- Simultaneous limits of outer scale and quality of the twist estimates. -/
def arrays : Filter Spot where
  sets := {s | ∃ A : ℕ, ∀ d, Budget A d → d ∈ s}
  univ_sets := ⟨0,fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨a,ha⟩ h
    exact ⟨a,fun d hd => h (ha d hd)⟩
  inter_sets := by
    rintro s t ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨max a b,fun d hd =>
      ⟨ha d (hd.weaken (le_max_left ..)),hb d (hd.weaken (le_max_right ..))⟩⟩

theorem arrays_iff {p : Spot → Prop} :
    (∀ᶠ d in arrays, p d) ↔ ∃ A : ℕ, ∀ d, Budget A d → p d := Iff.rfl

theorem base_large : Tendsto Spot.x arrays atTop := by
  refine tendsto_atTop.2 fun b => arrays_iff.mpr ⟨⌈b⌉₊,fun d hd => ?_⟩
  exact (Nat.le_ceil b).trans hd.1

theorem zone_eventually (A : ℕ) : ∀ᶠ d in arrays, Zone A d :=
  arrays_iff.mpr ⟨A,fun _ hd => hd.2 A le_rfl⟩

theorem tests_eventually (A : ℕ) : ∀ᶠ d in arrays, @TestsAt d.sig A d.x := by
  filter_upwards [zone_eventually A,base_large.eventually (eventually_gt_atTop 1),
    (R_tendsto.comp base_large).eventually_ge_atTop 0] with d h hx hr
  exact h _ hx hr (by rw [sub_self, abs_zero]; exact mul_nonneg (Nat.cast_nonneg _) hr)

/-- Extending any uniform conclusion to nearby bases for the *same* signal. -/
theorem shift_arrays_range {p : Spot → Prop} (hp : ∀ᶠ d in arrays, p d) (B : ℝ)
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ d in arrays, ∀ x : ℝ, d.x/C ≤ x → R x ≤ 2 * R d.x →
      |log x - log d.x| ≤ B * R d.x → p ⟨d.sig,x⟩ := by
  obtain ⟨A,hA⟩ := arrays_iff.mp hp
  let K := 2*A + ⌈B⌉₊
  filter_upwards [base_large.eventually (eventually_ge_atTop ((A:ℝ)*C)),
      (R_tendsto.comp base_large).eventually_ge_atTop 0, zone_eventually K] with d hl hr hz
  have hr : 0 ≤ R d.x := hr
  let _ : Signal := d.sig
  intro x hx hx' hnearBase
  refine hA _ ⟨le_of_mul_le_mul_right (hl.trans ((div_le_iff₀ hC).mp hx)) hC,?_⟩
  intro a ha y hy hy' hs
  have h1 : (a:ℝ) ≤ K := by exact_mod_cast (show a ≤ K by unfold K; omega)
  have h2 : 2*(a:ℝ)+B ≤ K := by
    unfold K
    push_cast
    linarith [Nat.le_ceil B, (Nat.cast_le (α := ℝ)).mpr ha]
  change |log y - log x| ≤ (a:ℝ) * R x at hs
  have he : |log y - log d.x| ≤ K * R d.x := by
    refine (abs_sub_le _ (log x) _).trans ?_
    linarith [mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg (α := ℝ) a),
      mul_le_mul_of_nonneg_right h2 hr]
  have htest := hz y hy hy' he
  change TestsAt a y
  have h3 := mul_le_mul_of_nonneg_right h1 hy'
  refine ⟨fun p hpri hlog => htest.acts p hpri (hlog.trans h3),?_⟩
  intro k hk q hq hlog χ t ht v hv hnear
  exact htest.twist k (hk.trans (by exact_mod_cast h1)) q (hlog.trans h3) χ t
    (ht.trans (pow_le_pow_right₀ hy.le (by exact_mod_cast h1))) v hv (hnear.trans h3)

/-- The lower bound used in the dyadic covering at the last level. -/
theorem shift_arrays {p : Spot → Prop} (hp : ∀ᶠ d in arrays, p d) (B : ℝ) :
    ∀ᶠ d in arrays, ∀ x : ℝ, d.x/8 ≤ x → R x ≤ 2 * R d.x →
      |log x - log d.x| ≤ B * R d.x → p ⟨d.sig,x⟩ :=
  shift_arrays_range hp B (by norm_num)

end Chowla.Ladder
