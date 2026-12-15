module

public import AffineElliott.Joint
public import AffineElliott.OneArray

/-! # A simultaneous first inverse theorem for unrestricted phase sites -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH

variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α ε δ : ℝ}

/-- A single instance of a large marked phase correlation. -/
structure PhaseInstance (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (α δ X : ℝ) where
  site : Fin k → PhaseSite
  admissible : ∀ j, (site j).admissible X α
  I : Finset ℕ
  interval : InScale X I
  w : ℕ → ℂ
  periodic : Weight M w
  large : δ*X ≤ ‖joint a b (fun j => (site j).value) w I‖

theorem PhaseInstance.fits (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hδ : 0 < δ) (hε : 0 < ε)
    (j : Fin k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ X : ℝ in atTop, ∀ s : PhaseInstance a b M α δ X,
      HasFit (s.site j).f X (s.site j).cutoff A ε := by
  by_contra h
  have bad (i : ℕ) : ∃ X : ℝ, i ≤ X ∧ ∃ s : PhaseInstance a b M α δ X,
      ¬ HasFit (s.site j).f X (s.site j).cutoff (i+1) ε := by
    by_contra! hn
    exact h ⟨i+1,by simp,eventually_atTop.mpr ⟨i,hn⟩⟩
  choose X hX s hn using bad
  have ht : Tendsto X atTop atTop := tendsto_atTop_mono hX tendsto_natCast_atTop_atTop
  have he : ∀ A : ℝ, 1 ≤ A → ∀ᶠ i in atTop,
      ¬ HasFit ((s i).site j).f (X i) ((s i).site j).cutoff A ε := by
    intro A _
    filter_upwards [(tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
      ht.eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually_ge_atTop A]
      with i hl hx hi hh
    exact hn i (hh.enlarge hl hx (by linarith) le_rfl)
  have hr (j : Fin k) : ∀ᶠ i in atTop, ((s i).site j).admissible (X i) α :=
    Eventually.of_forall (fun i => (s i).admissible j)
  have hm := ArrayLimit.prefix (s:=fun i => ((s i).site j).signal) (X:=X)
    (tendsto_arrays (no_fit_array ht hα hε (hr j) he)) hGRH
  have hv := joint_vanish ha hM ht (fun i => (s i).interval) (fun i => (s i).periodic)
    (fun i l => ((s i).site l).bound) (fun l => PhaseSite.fixed ht hα (hr l)) j hm
  obtain ⟨i,hi,hi'⟩ := ((ht.eventually_gt_atTop 0).and
    (hv.norm.eventually_lt_const (by simpa using hδ : ‖(0:ℂ)‖ < δ))).exists
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hi,div_lt_iff₀ hi] at hi'
  exact hi'.not_ge (s i).large

/-- At every positive threshold ε, a large phase correlation forces fits at
all sites in one fixed box with squared distance at most ε log log X. This
is the initial inverse step. It does not yet bound the resonance moments. -/
theorem weak_phase_inverse (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ X : ℝ in atTop, ∀ s : PhaseInstance a b M α δ X,
      ∀ j, HasFit (s.site j).f X (s.site j).cutoff A ε := by
  choose D hD ht using fun j => PhaseInstance.fits hGRH ha hM hα hδ hε j
  have hn (j) : 0 ≤ D j := zero_le_one.trans (hD j)
  refine ⟨1+∑ j, D j,le_add_of_nonneg_right (sum_nonneg fun j _ => hn j),?_⟩
  filter_upwards [eventually_all.mpr ht,tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with X h hl hx s j
  apply (h j s).enlarge hl hx _ le_rfl
  linarith [single_le_sum (f:=D) (fun l _ => hn l) (mem_univ j)]

end
end AffineElliott
end
