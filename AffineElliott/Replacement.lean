module

public import AffineElliott.Telescope

/-! # The model replacement formula for phases -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ}
    {w : ℕ → ℕ → ℂ} {I : ℕ → Finset ℕ} {α D δ : ℝ}

/-- The discrete model correlation, including the whole product of amplitudes. -/
def modelJoint (a : Fin k → ℕ) (b : Fin k → ℤ) (X α : ℝ)
    (s : Fin k → PhaseSite) (c : Fin k → Candidate) (w : ℕ → ℂ) (I : Finset ℕ) :=
  (∏ j, (s j).amplitude X (splitScale X α) (c j).H) *
    joint a b (fun j => positivePart ((s j).model (splitScale X α) (c j).H)) w I

theorem approx_joint (a : Fin k → ℕ) (b : Fin k → ℤ) (x α : ℝ)
    (s : Fin k → PhaseSite) (c : Fin k → Candidate) (w : ℕ → ℂ) (I : Finset ℕ) :
    joint a b (fun j => (s j).approx x (splitScale x α) (c j).H) w I =
    modelJoint a b x α s c w I := by
  rw [modelJoint,joint,joint,mul_sum]
  exact sum_congr rfl fun n _ => by simp only [PhaseSite.approx,prod_mul_distrib]; ring

theorem split_grows (hα : 0 < α) : Tendsto (fun x => splitScale x α) atTop atTop :=
  tendsto_exp_atTop.comp (log_power_grows (show 0 < α/3 by positivity))

theorem PhaseSite.fixed_model {s : ℕ → PhaseSite} (c : ℕ → Candidate)
    (hX : Tendsto X atTop atTop) (hα : 0 < α) :
    FixedDilations (fun i => (s i).approx (X i) (splitScale (X i) α) (c i).H)
      (fun i => (s i).f) := by
  intro d hd
  filter_upwards [((split_grows hα).comp hX).eventually_ge_atTop d] with i hi
  exact ⟨(s i).phase.2 d hd,fun n hn => (s i).approx_acts _ (c i).phase hd hi hn⟩

/-- Equation (replace) in the phase case, before splitting the periodic and real factors. -/
theorem phase_replacement (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hX : Tendsto X atTop atTop)
    (hI : ∀ i, InScale (X i) (I i)) (hw : ∀ i, Weight M (w i))
    (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    {s : ℕ → Fin k → PhaseSite} {c : ℕ → Fin k → Candidate}
    (hs : ∀ j, ∀ᶠ i in atTop, (s i j).admissible (X i) α)
    (hc : ∀ j, ∀ᶠ i in atTop, (c i j).fits (s i j) (X i) D (fitCost α)) :
    Tendsto (fun i => (joint a b (fun j => (s i j).value) (w i) (I i) -
      modelJoint a b (X i) α (s i) (c i) (w i) (I i)) / (X i:ℂ)) atTop (𝓝 0) := by
  simp_rw [← approx_joint]
  refine replace_sites ha hM hX hI hw (fun i j => (s i j).bound)
    (fun i j => (s i j).approx_bound _ _ (c i j).phase)
    (fun j => PhaseSite.fixed hX hα (hs j))
    (fun j => PhaseSite.fixed_model (fun i => c i j) hX hα) ?_
  intro j
  have e := subtraction_control hGRH (s:=fun i => s i j) (c:=fun i => c i j)
    hX hα hu hD (hs j) (hc j)
  have ht : ArrayControl X (fun i => (s i j).remainder (c i j) (X i) α) :=
    ⟨hX,⟨α/3,by positivity,e.1⟩,⟨subtractRate α,(subtraction_parameters hα hu).1,e.2⟩⟩
  exact ArrayLimit.prefix (s:=fun i => (s i j).remainder (c i j) (X i) α) (X:=X)
    (tendsto_arrays ht) hGRH

theorem phase_replacement_uniform (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ (s : Fin k → PhaseSite) (c : Fin k → Candidate),
    (∀ j, (s j).admissible x α) → (∀ j, (c j).fits (s j) x D (fitCost α)) →
    ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale x I →
    ‖joint a b (fun j => (s j).value) w I - modelJoint a b x α s c w I‖ ≤ δ*x := by
  by_contra h
  have bad (i : ℕ) : ∃ x : ℝ, i ≤ x ∧ ∃ (s : Fin k → PhaseSite) (c : Fin k → Candidate),
      (∀ j, (s j).admissible x α) ∧ (∀ j, (c j).fits (s j) x D (fitCost α)) ∧
      ∃ w : ℕ → ℂ, Weight M w ∧ ∃ I : Finset ℕ, InScale x I ∧
        δ*x < ‖joint a b (fun j => (s j).value) w I - modelJoint a b x α s c w I‖ := by
    by_contra! he
    exact h (eventually_atTop.mpr ⟨i,he⟩)
  choose X hX s c hs hc w hw I hI he using bad
  have ht : Tendsto X atTop atTop := tendsto_atTop_mono hX tendsto_natCast_atTop_atTop
  have hv := phase_replacement hGRH ha hM ht hI hw hα hu hD (s:=s) (c:=c)
    (fun j => Eventually.of_forall fun i => hs i j)
    (fun j => Eventually.of_forall fun i => hc i j)
  obtain ⟨i,hi,hi'⟩ := ((ht.eventually_gt_atTop 0).and
    (hv.norm.eventually_lt_const (by simpa using hδ : ‖(0:ℂ)‖ < δ))).exists
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hi,div_lt_iff₀ hi] at hi'
  exact hi'.not_ge (he i).le

end
end AffineElliott
end
