module

public import AffineElliott.Dickman

/-! # The top Poisson–Dirichlet coordinate has a continuous distribution -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory

variable {θ : ℝ}

theorem pd_cdf (hθ : 0 < θ) :
    (pdLaw : Measure Profile).real {x | topMass x ≤ θ} = dickman (1/θ) := by
  have ht : MeasurableSet {x | topMass x ≤ θ} := measurableSet_le (by fun_prop) measurable_const
  rw [dickman, pdMean_eq (topTest_measurable _), ← integral_indicator_one ht]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [topTest,Set.indicator,Set.mem_ofPred_eq,Pi.one_apply,div_mul_eq_mul_div,
    div_le_iff₀ hθ,one_mul]

theorem pd_strict_cdf (hθ : 0 < θ) :
    (pdLaw : Measure Profile).real {x | topMass x < θ} = dickman (1/θ) := by
  apply le_antisymm
  · rw [← pd_cdf hθ]
    exact measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ h => le_of_lt h)
  have h : Tendsto (fun u : ℝ => dickman (1/u)) (𝓝[<] θ) (𝓝 (dickman (1/θ))) :=
    (show ContinuousAt (fun u : ℝ => dickman (1/u)) θ by fun_prop (disch := positivity)
      ).continuousWithinAt
  apply le_of_tendsto h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hθ)] with u hu hp
  rw [← pd_cdf (show 0 < u from hp)]
  exact measureReal_mono fun _ h => lt_of_le_of_lt h hu

theorem pd_tail (hθ : 0 < θ) :
    (pdLaw : Measure Profile).real {x | θ < topMass x} = 1 - dickman (1/θ) := by
  have he : {x | θ < topMass x} = {x | topMass x ≤ θ}ᶜ := by ext; simp
  rw [he, measureReal_compl (measurableSet_le (by fun_prop) measurable_const),
    probReal_univ, pd_cdf hθ]

theorem topMass_nonpositive (hθ : θ ≤ 0) : (pdLaw : Measure Profile) {x | topMass x = θ} = 0 := by
  change uniforms.map pd _ = 0
  rw [Measure.map_apply pd_measurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
  have he : uniforms {ω | ω 0 = 0} = 0 := by
    have hm : uniforms.map (fun ω => ω 0) = (volume : Measure unitInterval) :=
      Measure.infinitePi_map_eval (fun _ : ℕ => (volume : Measure unitInterval)) 0
    have h := congrArg (fun μ : Measure unitInterval => μ {0}) hm
    simpa only [Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _),
      measure_singleton, Set.preimage, Set.mem_singleton_iff] using h
  apply measure_mono_null _ he
  intro ω hω
  change topMass (pd ω) = θ at hω
  rw [pd_unfold, topMass_stick] at hω
  exact Subtype.ext (le_antisymm ((le_max_left _ _).trans (hω.le.trans hθ)) (ω 0).property.1)

theorem topMass_no_atoms (θ : ℝ) : (pdLaw : Measure Profile) {x | topMass x = θ} = 0 := by
  rcases le_or_gt θ 0 with h|h
  · exact topMass_nonpositive h
  have he : {x | topMass x = θ} = {x | topMass x ≤ θ} \ {x | topMass x < θ} := by
    ext x
    simp [le_antisymm_iff]
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  rw [he, measureReal_sdiff (fun _ h => le_of_lt h) (measurableSet_lt (by fun_prop) measurable_const),
    pd_cdf h, pd_strict_cdf h, sub_self]

end
end AffineElliott
end
