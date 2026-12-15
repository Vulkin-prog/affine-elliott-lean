module

public import AffineElliott.RemoveHeight
public import AffineElliott.PartialSwitch

/-! # Uniform ranges and witnesses for one unrestricted cutoff -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M d : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ}
  {v : Fin (k+1) → ℝ} {α K B R δ : ℝ} {X : ℕ → ℝ}
  {s : ℕ → Fin (k+1) → GeneralSite} {w : ℕ → ℕ → ℂ}
  {u : ℕ → ℝ} {c : ℕ → Fin k → Candidate} {e : ℕ → Fin (k+1) → Candidate}

/-- The analytic input is vacuous for a single site. -/
def FreeAssumption (k : ℕ) := 0 < k → DirichletLNonvanishingRightOfHalf

def FreeRange (s : Fin (k+1) → GeneralSite) (x α R : ℝ) :=
  R ≤ (s 0).cutoff ∧ (s 0).cutoff ≤ x ∧
  ∀ j : Fin k, (s j.succ).admissible x α

def FreeSites (X : ℕ → ℝ) (s : ℕ → Fin (k+1) → GeneralSite) (α : ℝ) :=
  ∀ R : ℝ, ∀ᶠ i in atTop, FreeRange (s i) (X i) α R

def SystemFit {r : ℕ} (v : Fin r → ℝ) (s : Fin r → GeneralSite)
    (c : Fin r → Candidate) (x K : ℝ) :=
  Resonance v (fun j => (c j).t) x K ∧ ∀ j, FixedFit (s j) (c j) K

def TailFit (v : Fin (k+1) → ℝ) (s : Fin (k+1) → GeneralSite)
    (u : ℝ) (c : Fin k → Candidate) (x K : ℝ) :=
  Resonance v (tailHeights u c) x K ∧ ∀ j, FixedFit (s j.succ) (c j) K

theorem FreeSites.tail (h : FreeSites X s α) :
    ∀ᶠ i in atTop, ∀ j : Fin k, (s i j.succ).admissible (X i) α :=
  (h 0).mono fun _ hi => hi.2.2

theorem FreeSites.growing (h : FreeSites X s α) (hX : Tendsto X atTop atTop) (hα : 0 < α) :
    GrowingSites X s := by
  constructor
  · intro j
    cases j using Fin.cases with
    | zero => exact tendsto_atTop.mpr fun A => (h A).mono fun _ hi => hi.1
    | succ j =>
      exact tendsto_atTop_mono' _ (h.tail.mono fun i hi => (hi j).1)
        (tendsto_exp_atTop.comp ((log_power_grows hα).comp hX))
  filter_upwards [h 0] with i hi j
  cases j using Fin.cases with
  | zero => exact hi.2.1
  | succ j => exact (hi.2.2 j).2

theorem FreeSites.lower (h : FreeSites X s α) (hX : Tendsto X atTop atTop)
    {β : ℝ} (hle : β ≤ α) : FreeSites X s β := by
  intro R
  filter_upwards [h R,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1] with i hi hl
  exact ⟨hi.1,hi.2.1,fun j => ⟨(exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hl hle)).trans
    (hi.2.2 j).1,(hi.2.2 j).2⟩⟩

theorem SystemFit.tail {x : ℝ} {s : Fin (k+1) → GeneralSite} {e : Fin (k+1) → Candidate}
    (h : SystemFit v s e x K) : TailFit v s (e 0).t (remaining e) x K := by
  refine ⟨?_,fun j => h.2 _⟩
  have he : tailHeights (e 0).t (remaining e) = fun j => (e j).t := by
    funext j
    cases j using Fin.cases <;> simp [tailHeights,remaining]
  rw [he]
  exact h.1

theorem SystemFit.simultaneous {r : ℕ} {v : Fin r → ℝ} {s : Fin r → GeneralSite}
    {c : Fin r → Candidate} {x : ℝ} (h : SystemFit v s c x K) :
    Simultaneous v (fun j => (s j).f) (fun j => (s j).cutoff) x K :=
  ⟨_,h.1,fun j => (h.2 j).close⟩

theorem Simultaneous.system {r : ℕ} {v : Fin r → ℝ} {s : Fin r → GeneralSite} {x : ℝ}
    (h : Simultaneous v (fun j => (s j).f) (fun j => (s j).cutoff) x K) :
    ∃ c : Fin r → Candidate, SystemFit v s c x K := by
  obtain ⟨t,ht,hh⟩ := h
  choose c he hc using fun j => Close.candidate (hh j)
  exact ⟨c,by simpa only [he] using ht,hc⟩

theorem Paired.Preliminary.tail {x : ℝ} {s : Fin (k+1) → GeneralSite}
    (h : Paired.Preliminary v (remaining s) x K) :
    ∃ (u : ℝ) (c : Fin k → Candidate), TailFit v s u c x K := by
  obtain ⟨t,ht,hh⟩ := h
  choose c he hc using fun j => Close.candidate (hh j)
  refine ⟨-∑ j, t j,c,?_,hc⟩
  simpa only [tailHeights,Paired.fill,he] using ht

theorem tail_matches (ha : Forms a b) (hα : 0 < α) (hK : 1 ≤ K)
    (hX : Tendsto X atTop atTop)
    (ht : ∀ᶠ i in atTop, TailFit (beta a b) (s i) (u i) (c i) (X i) K) :
    ∀ᶠ i in atTop, ∀ j : Fin k,
      (c i j).matchesSite (s i j.succ) (X i) ((↑(k+1:ℕ):ℝ)+1) (fitCost α/4) := by
  have h₀ : 0 < fitCost α/4 := div_pos (fitCost_pos hα) (by norm_num)
  filter_upwards [ht,(tendsto_log_atTop.comp hX).eventually_ge_atTop K,
    (loglog_grows.comp hX).eventually_ge_atTop (K/(fitCost α/4)),
    hX.eventually_ge_atTop 1,hX.eventually_ge_atTop (amplification (beta a b)*K)]
    with i hi hl he hy hp j
  apply Candidate.standard.matches _ (hK.trans hl)
  refine ⟨(hi.2 j).1.trans hl,?_,(hi.2 j).2.trans ?_⟩
  · have hh := height_bound ha.2.2 hy (zero_le_one.trans hK) hi.1 j.succ
    simp only [tailHeights,Fin.cons_succ] at hh
    apply hh.trans
    apply (mul_le_mul_of_nonneg_right hp (pow_nonneg (zero_le_one.trans hy) _)).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ hy (by omega)
  rw [mul_comm]
  exact (div_le_iff₀ h₀).mp he

end
end AffineElliott
end
