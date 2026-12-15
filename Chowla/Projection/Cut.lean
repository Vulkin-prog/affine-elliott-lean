module

public import Chowla.Projection.Local
public import Mathlib.Order.Filter.AtTopBot.Finite

/-! # Lifting arbitrary outer scales to integer cutoffs

A row is selected separately in each fibre of the integer cutoff.
All choices are allowed and empty fibres carry the zero signal.
-/
@[expose] public noncomputable section
open Finset Filter
open scoped Topology
namespace Chowla.Projection
open Levels Ladder Wave Law

/-- Uniformly over all choices of one index per cutoff, a large cutoff
cannot have come from any bounded set of indices. -/
theorem fibre_eventually (N k : ℕ → ℕ) {p : ℕ → Prop} (h : ∀ᶠ i in atTop, p i) :
    ∀ᶠ n in atTop, N (k n) = n → p (k n) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop ((range M).sup N)] with n hn he
  apply hM
  by_contra! h
  have hh := le_sup (f := N) (mem_range.mpr h)
  omega

theorem tendsto_fibres {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {F : ℕ → ℝ}
    (h : ∀ k : ℕ → ℕ, ∃ G : ℕ → ℝ, Tendsto G atTop (𝓝 0) ∧
      ∀ n, N (k n) = n → G n = F (k n)) :
    Tendsto F atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let bad := fun n i => N i = n ∧ ¬dist (F i) 0 < ε
  have pick (n) : ∃ i, (∃ j, bad n j) → bad n i := by
    by_cases h : ∃ j, bad n j
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨0,fun e => (h e).elim⟩
  choose k hk using pick
  obtain ⟨G,hG,he⟩ := h k
  filter_upwards [hN.eventually (Metric.tendsto_nhds.mp hG ε hε)] with i hi
  by_contra hh
  obtain ⟨hk',hv⟩ := hk (N i) ⟨i,rfl,hh⟩
  rw [he _ hk'] at hi
  exact hv hi

def chooseRow (N k : ℕ → ℕ) (y : Obs) : Obs :=
  fun n => if N (k n) = n then y (k n) else fun _ => 0

theorem choose_bound {y : Obs} (hy : UnitBound y) (N k : ℕ → ℕ) :
    UnitBound (chooseRow N k y) := by
  intro n m
  unfold chooseRow
  split
  · exact hy ..
  · simp

def Dilates (y : Obs) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ᶠ i in atTop, ∀ n, y i (d*n) = L d * y i n

theorem choose_dilates {y : Obs} (hy : Dilates y) (N k : ℕ → ℕ) :
    Dilates (chooseRow N k y) := by
  intro d hd
  filter_upwards [fibre_eventually N k (hy d hd)] with n hn m
  unfold chooseRow
  split
  next he => exact hn he m
  next => simp

theorem mean_zero {y : ℕ → ℝ} (hy : ∀ n, |y n| ≤ 1) (he : y = fun _ => 0)
    (W : Waves) (x h : ℕ) :
    @Ladder.mean (realSignal y hy) W x h ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  apply @sum_peak_le (realSignal y hy) W h 0
  intro A _
  have he' (n : ℕ) : @plain (realSignal y hy) n = 0 := by
    change @signalAt (realSignal y hy) n = 0
    rw [real_at,he]
    simp
  simp only [corr,he',zero_mul,sum_const_zero,norm_zero,le_refl]

/-- Local estimates pass to every selection of rows and every fixed
multiple of the original scale. -/
theorem choose_local {X : ℕ → ℝ} (hX : Tendsto X atTop atTop)
    {t : ℝ} (ht : 0 < t) (k : ℕ → ℕ) {y : Obs} (hy : UnitBound y)
    {W : Waves} (h : UniformLocal X (fun i => realSignal (y i) (hy i)) W) :
    let N := fun i => ⌊t * X i⌋₊
    let v := chooseRow N k y
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, Across fun n x =>
      @Ladder.mean (realSignal (v n) (choose_bound hy N k n)) W ⌈x⌉₊ h ≤ ε := by
  intro N v ε he
  filter_upwards [h ε he] with H hH a b ha hb
  filter_upwards [fibre_eventually N k (hH (a*t/2) ((b+1)*t) (by positivity) (by positivity)),
    fibre_eventually N k (hX.eventually_ge_atTop 0),eventually_ge_atTop 1] with n hn hx h1 x hl hu
  by_cases hne : N (k n) = n
  · have hg : v n = y (k n) := ite_eq_left hne
    have heq : realSignal (v n) (choose_bound hy N k n) = realSignal (y (k n)) (hy (k n)) :=
      by simp only [realSignal,hg]
    rw [heq]
    apply hn hne
    · have hx' : t * X (k n) < (n:ℝ)+1 := by
        have hlt := Nat.lt_floor_add_one (t * X (k n))
        change _ < (N (k n):ℝ) + 1 at hlt
        rwa [hne] at hlt
      have h₁ : (1:ℝ) ≤ n := by exact_mod_cast h1
      exact le_trans (by nlinarith) (hl.trans (Nat.le_ceil x))
    · have hx' := Nat.floor_le (mul_nonneg ht.le (hx hne))
      change (N (k n):ℝ) ≤ _ at hx'
      rw [hne] at hx'
      have h₁ : (1:ℝ) ≤ n := by exact_mod_cast h1
      have h₂ := Nat.ceil_lt_add_one (le_trans (by positivity) hl)
      nlinarith
  · exact (mean_zero _ (show v n = fun _ => 0 from ite_eq_right hne) W _ _).trans he.le

end Chowla.Projection
