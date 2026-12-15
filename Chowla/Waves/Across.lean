module

public import Chowla.Waves.Prefix
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Tactic.Linarith

/-! # A real observation on all comparable dyadic windows -/
@[expose] public noncomputable section
open Filter Finset
namespace Chowla
namespace Law.Cut

/-- The array at a scale, equipped with the sign action at positive integers. -/
def sig (u : Cut) (N : ℕ) : Signal where
  value := fun n => u.y N n
  phase := fun p => if p = 0 then 1 else ↑(L p)
  bound n := by simpa using u.unit N n
  unit p := by
    split
    · simp
    next h => simpa using abs_L_eq (Nat.pos_of_ne_zero h)

theorem at_pos (u : Cut) (N : ℕ) {n : ℕ} (hn : 0 < n) :
    @signalAt (u.sig N) n = ↑(u.y N n) := by
  change (if n = 0 then (0:ℂ) else ↑(u.y N n)) = _
  rw [if_neg hn.ne']

theorem finite_acts (u : Cut) (H : ℕ) :
    ∀ᶠ N in atTop, ∀ p : ℕ, p.Prime → p ≤ H → ∀ n,
      @signalAt (u.sig N) (p*n) = @rot (u.sig N) p * @signalAt (u.sig N) n := by
  have h : ∀ᶠ N in atTop, ∀ p ∈ Icc 1 H, ∀ n, u.y N (p*n) = L p * u.y N n :=
    (Icc 1 H).eventually_all.mpr fun p hp => u.scale p (mem_Icc.mp hp).1
  filter_upwards [h] with N he p hp hh n
  by_cases hn : n = 0
  · simp [hn,signalAt]
  rw [u.at_pos N (Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hn)), u.at_pos N (Nat.pos_of_ne_zero hn),
    he p (mem_Icc.mpr ⟨hp.pos,hh⟩) n]
  change _ = (if p = 0 then (1:ℂ) else ↑(L p)) * _
  simp [hp.ne_zero]

end Law.Cut
namespace Wave

/-- Uniformity on any fixed compact set of positive scale ratios. -/
def Across (P : ℕ → ℝ → Prop) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → ∀ᶠ N : ℕ in atTop,
    ∀ X : ℝ, a*N ≤ X → X ≤ b*N → P N X

namespace Across
variable {P Q : ℕ → ℝ → Prop}

theorem of_eventually {p : ℝ → Prop} (h : ∀ᶠ X in atTop, p X) :
    Across fun _ X => p X := by
  intro a b ha _
  obtain ⟨C,hC⟩ := eventually_atTop.mp h
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop ha).eventually_ge_atTop C]
    with N hN X hx _
  exact hC X (hN.trans hx)

theorem and (hp : Across P) (hq : Across Q) : Across fun N X => P N X ∧ Q N X := by
  intro a b ha hb
  filter_upwards [hp a b ha hb,hq a b ha hb] with N h k X hx hy
  exact ⟨h X hx hy,k X hx hy⟩

theorem mul (hp : Across P) {c : ℝ} (hc : 0 < c) : Across fun N X => P N (c*X) := by
  intro a b ha hb
  filter_upwards [hp (c*a) (c*b) (by positivity) (by positivity)] with N h X hx hy
  apply h
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hx hc.le
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hy hc.le

end Across
open Law Levels Levels.Harmonic

/-- The weighting is introduced only after a fixed detection length has been chosen. -/
def MarkedDecay (u : Cut) (A : Source) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℕ in atTop,
    Across fun N X => best A.system (@weighted (u.sig N) P) X P 1 ≤ ε

end Wave
end Chowla
