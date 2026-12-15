/- Modified for complex arrays and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.Ladder.Last

/-! # The maximal local correlation for arbitrarily slowly growing lengths -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
set_option linter.concreteInstances false

@[expose] public section
noncomputable section
open Filter
open scoped Topology

namespace Chowla.Ladder
variable [σ₀ : Chowla.Signal]
open Levels Levels.Harmonic

/-- The maximum is taken after the starting point is chosen. -/
def peak (W : Waves) (u h : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ a ∈ W.atoms, On u h a ∧ ‖corr plain a (Finset.Ico u (u+h))‖ = v}

def mean (W : Waves) (x h : ℕ) : ℝ :=
  (∑ u ∈ Finset.Ico x (2*x), peak W u h) / (x*h:ℝ)

theorem peak_nonneg (W : Waves) (u h : ℕ) : 0 ≤ peak W u h := by
  apply Real.sSup_nonneg
  rintro _ ⟨a,_,_,rfl⟩
  exact norm_nonneg _

theorem mean_nonneg (W : Waves) (x h : ℕ) : 0 ≤ mean W x h :=
  div_nonneg (Finset.sum_nonneg fun _ _ => peak_nonneg _ _ _) (by positivity)

variable {W : Waves} {x h N M J : ℕ} {v c b a C η : ℝ}

/-- Finite sums of suprema are bounded by the same bound as all
independent choices. No maximizer or compactness assumption enters. -/
theorem sum_peak_le (s : Finset ℕ)
    (hb : ∀ A : ℕ → Word, (∀ u ∈ s, A u ∈ W.atoms ∧ On u h (A u)) →
      ∑ u ∈ s, ‖corr plain (A u) (Finset.Ico u (u+h))‖ ≤ v) :
    ∑ u ∈ s, peak W u h ≤ v := by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    simpa using hb 0 (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,← le_sub_iff_add_le]
    unfold peak
    refine csSup_le ?_ ?_
    · exact ⟨0,0,W.zero,fun n hn => (hn rfl).elim,by simp [corr]⟩
    rintro _ ⟨a,ha,ha',rfl⟩
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    apply ih
    intro A hA
    have hb' := hb (Function.update A i a) (by
      intro u hu
      rcases Finset.mem_insert.mp hu with he|hu
      · subst u
        simpa using And.intro ha ha'
      · have hne : u ≠ i := fun e => hi (e ▸ hu)
        simpa only [Function.update_of_ne hne] using hA u hu)
    rw [Finset.sum_insert hi,Function.update_self] at hb'
    have he : ∑ u ∈ s, ‖corr plain (Function.update A i a u) (Finset.Ico u (u+h))‖ =
        ∑ u ∈ s, ‖corr plain (A u) (Finset.Ico u (u+h))‖ := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Function.update_of_ne (show u ≠ i from fun e => hi (e ▸ hu))]
    rw [he] at hb'
    linarith

/-- No lower bound on h as a function of x is required. -/
theorem mean_le (hb : 0 < b) (he : 0 < η) (hC : 0 ≤ C) (hJ : 2 ≤ J)
    (hphase : Phased W) (ht : Tail c b C J M) (d₀ : Early W c M)
    (hx : Big x a η) (hl : M ≤ height x) (late : Late W x a b c C η J)
    (hh : 2^M ≤ h) (hh' : h ≤ x) :
    mean W x h ≤ b := by
  have hpos : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hx' := hpos.trans_le hh'
  unfold mean
  rw [div_le_iff₀ (by positivity),← mul_assoc]
  apply sum_peak_le
  intro A hA
  exact (sliding_bound hb he hC hJ hphase ht d₀ hx hl late hh hh'
    ⟨fun u hu => (hA u hu).1,fun u hu => (hA u hu).2⟩).le

omit σ₀ in
/-- A threshold independent of the input array, provided the terminal
bound is available at the scale of the sliding average. -/
theorem uniform_at (hc : 0 < c) (hc' : c < 1) (hphase : Phased W) (early : Early W c N)
    (hb : 0 < b) (ha : 0 < a) (he : 0 < η) (hC : 0 ≤ C) (hJ : 2 ≤ J) :
    ∃ D : ℕ, ∀ x h : ℕ, D ≤ h → h ≤ x → ∀ [_s : Signal],
      Late W x a b c C η J → mean W x h ≤ b := by
  obtain ⟨m,hm,ht⟩ := tail_exists (C := C) hc hc' hb J N
  have hd : Early W c m := fun H hh => early H (hm.trans hh)
  have h₁ := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (big_eventually ha he)
  have h₂ := (height_tendsto.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop m
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.1 (h₁.and h₂)
  refine ⟨max x₀ (2^m),?_⟩
  intro x h hh hh' s hl
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp hh
  obtain ⟨hx,hh₀⟩ := hx₀ x (h₃.trans hh')
  exact mean_le hb he hC hJ hphase ht hd hx hh₀ hl h₄ hh'

end Chowla.Ladder
