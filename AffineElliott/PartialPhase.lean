module

public import AffineElliott.OneSlow
public import AffineElliott.GeneralReplacement
public import AffineElliott.NeighborSums

/-! # Replacement of any selected subfamily with unrestricted auxiliary cutoffs -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
namespace PartialModel
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ}
    {w : ℕ → ℕ → ℂ} {I : ℕ → Finset ℕ} {α D ε δ : ℝ}
    {m : Fin k → Bool}

def phase (x α : ℝ) (m : Fin k → Bool) (s : Fin k → PhaseSite) (c : Fin k → Candidate)
    (j : Fin k) := if m j then (s j).approx x (splitScale x α) (c j).H else (s j).value

theorem phase_limit (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hX : Tendsto X atTop atTop)
    (hI : ∀ i, InScale (X i) (I i)) (hw : ∀ i, Weight M (w i))
    (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    {s : ℕ → Fin k → PhaseSite} {c : ℕ → Fin k → Candidate}
    (hy : ∀ j, Tendsto (fun i => (s i j).cutoff) atTop atTop)
    (hs : ∀ j, m j = true → ∀ᶠ i in atTop, (s i j).admissible (X i) α)
    (hc : ∀ j, m j = true → ∀ᶠ i in atTop, (c i j).fits (s i j) (X i) D (fitCost α)) :
    Tendsto (fun i => (joint a b (fun j => (s i j).value) (w i) (I i) -
      joint a b (phase (X i) α m (s i) (c i)) (w i) (I i)) / (X i:ℂ)) atTop (𝓝 0) := by
  have hd j := value_fixed (s:=fun i => s i j) (hy j)
  refine replace_sites ha hM hX hI hw (fun i j => (s i j).bound) ?_ hd ?_ ?_
  · intro i j
    unfold phase
    split
    · exact (s i j).approx_bound _ _ (c i j).phase
    exact (s i j).bound
  · intro j
    by_cases hm : m j = true
    · simp only [phase,ite_eq_left hm]
      exact PhaseSite.fixed_model (fun i => c i j) hX hα
    simpa only [phase,ite_eq_right hm] using hd j
  intro j
  by_cases hm : m j = true
  · simp only [phase,ite_eq_left hm]
    have e := subtraction_control hGRH (s:=fun i => s i j) (c:=fun i => c i j)
      hX hα hu hD (hs j hm) (hc j hm)
    have ht : ArrayControl X (fun i => (s i j).remainder (c i j) (X i) α) :=
      ⟨hX,⟨α/3,by positivity,e.1⟩,⟨subtractRate α,(subtraction_parameters hα hu).1,e.2⟩⟩
    exact ArrayLimit.prefix (s:=fun i => (s i j).remainder (c i j) (X i) α) (X:=X)
      (tendsto_arrays ht) hGRH
  simpa only [phase,ite_eq_right hm,sub_self,zero_div] using prefix_zero hX

theorem phase_uniform (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    (m : Fin k → Bool) (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ x : ℝ, B ≤ x → ∀ (s : Fin k → PhaseSite) (c : Fin k → Candidate),
      (∀ j, B ≤ (s j).cutoff) → (∀ j, m j = true → (s j).admissible x α) →
      (∀ j, m j = true → (c j).fits (s j) x D (fitCost α)) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale x I →
      ‖joint a b (fun j => (s j).value) w I - joint a b (phase x α m s c) w I‖ ≤ δ*x := by
  by_contra! h
  choose X hX s c hy hs hc w hw I hI he using (fun i : ℕ => h i)
  have ht : Tendsto X atTop atTop := tendsto_atTop_mono hX tendsto_natCast_atTop_atTop
  have hv := phase_limit hGRH ha hM ht hI hw hα hu hD (m:=m) (s:=s) (c:=c)
    (fun j => tendsto_atTop_mono (fun i => hy i j) tendsto_natCast_atTop_atTop)
    (fun j hm => Eventually.of_forall fun i => hs i j hm)
    (fun j hm => Eventually.of_forall fun i => hc i j hm)
  obtain ⟨i,hi,hi'⟩ := ((ht.eventually_gt_atTop 0).and
    (hv.norm.eventually_lt_const (by simpa using hδ : ‖(0:ℂ)‖ < δ))).exists
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hi,div_lt_iff₀ hi] at hi'
  exact hi'.not_ge (he i).le

end PartialModel

end
end AffineElliott
end
