module

public import AffineElliott.SignedLaw
public import AffineElliott.LargestStick

/-! # Null boundaries and exact probabilities for simultaneous top-coordinate and sign tests -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory

theorem nullBoundary_inter {D : Type} [TopologicalSpace D] [MeasurableSpace D] {μ : Measure D}
    {U V : Set D} (hu : μ (frontier U) = 0) (hv : μ (frontier V) = 0) :
    μ (frontier (U ∩ V)) = 0 :=
  measure_mono_null (frontier_inter_subset _ _) (measure_union_null
    (measure_mono_null Set.inter_subset_left hu) (measure_mono_null Set.inter_subset_right hv))

theorem nullBoundary_all {D ι : Type} [TopologicalSpace D] [MeasurableSpace D] {μ : Measure D}
    [Fintype ι] {U : ι → Set D} (hu : ∀ i, μ (frontier (U i)) = 0) :
    μ (frontier {x | ∀ i, x ∈ U i}) = 0 := by
  have h (s : Finset ι) : μ (frontier {x | ∀ i ∈ s, x ∈ U i}) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [show {x | ∀ j ∈ insert i s, x ∈ U j} = U i ∩ {x | ∀ j ∈ s, x ∈ U j} by ext; simp]
      exact nullBoundary_inter (hu _) ih
  simpa using h univ

def signHalf (b : Bool) := {s : ℝ | 0 < signReal b * s}

theorem signHalf_open (b : Bool) : IsOpen (signHalf b) :=
  isOpen_lt continuous_const (continuous_const.mul continuous_id)

theorem signHalf_match (b c : Bool) : signReal c ∈ signHalf b ↔ c = b := by
  cases b <;> cases c <;> norm_num [signReal, signHalf]

theorem signHalf_prob (b : Bool) : (fairSign : Measure ℝ).real (signHalf b) = 1/2 := by
  rw [fairSign, sampleLaw_event univ_nonempty _ _ (signHalf_open _).measurableSet]
  rw [show univ.filter (fun i => signReal i ∈ signHalf b) = {b} by ext; simp [signHalf_match]]
  simp

theorem signHalf_null (b : Bool) : (fairSign : Measure ℝ) (frontier (signHalf b)) = 0 := by
  have h₀ : (fairSign : Measure ℝ) {0} = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    rw [fairSign, sampleLaw_event univ_nonempty _ _ (measurableSet_singleton _)]
    have he (c : Bool) : signReal c ≠ 0 := by cases c <;> norm_num [signReal]
    simp [he]
  apply measure_mono_null _ h₀
  intro s hs
  have hh := frontier_lt_subset_eq (continuous_const (y := (0:ℝ)))
    (continuous_const.mul continuous_id : Continuous (fun s : ℝ => signReal b * s)) hs
  have he : 0 = signReal b * s := hh
  exact (mul_eq_zero.mp he.symm).resolve_left (by cases b <;> norm_num [signReal])

def largeEvent (θ : ℝ) := {x : Profile | θ < topMass x}

def largeProbability (θ : ℝ) := if θ ≤ 0 then 1 else 1 - dickman (1/θ)

theorem largeEvent_open (θ : ℝ) : IsOpen (largeEvent θ) :=
  isOpen_lt continuous_const topMass_continuous

theorem largeEvent_prob (θ : ℝ) :
    (pdLaw : Measure Profile).real (largeEvent θ) = largeProbability θ := by
  rw [largeProbability]
  split_ifs with h
  · have hn : (pdLaw : Measure Profile) {x | topMass x ≤ θ} = 0 := by
      change uniforms.map pd _ = 0
      rw [Measure.map_apply pd_measurable (measurableSet_le (by fun_prop) measurable_const)]
      have ha := topMass_no_atoms 0
      change uniforms.map pd _ = 0 at ha
      rw [Measure.map_apply pd_measurable (measurableSet_eq_fun (by fun_prop) measurable_const)] at ha
      exact measure_mono_null (fun ω hω => le_antisymm
        ((show topMass (pd ω) ≤ θ from hω).trans h) (topMass_range ω).1) ha
    rw [show largeEvent θ = {x | topMass x ≤ θ}ᶜ by ext; simp [largeEvent],
      measureReal_compl (measurableSet_le (by fun_prop) measurable_const),
      probReal_univ, measureReal_def, hn]
    simp
  exact pd_tail (lt_of_not_ge h)

theorem largeEvent_null (θ : ℝ) : (pdLaw : Measure Profile) (frontier (largeEvent θ)) = 0 :=
  measure_mono_null (fun _ h =>
    Eq.symm (show θ = _ from frontier_lt_subset_eq continuous_const topMass_continuous h))
    (topMass_no_atoms θ)

def selectedSite (θ : ℝ) (b : Bool) := largeEvent θ ×ˢ signHalf b

theorem selectedSite_prob (θ : ℝ) (b : Bool) :
    (signedPD : Measure SignedProfile).real (selectedSite θ b) = largeProbability θ / 2 := by
  change ((pdLaw : Measure Profile).prod (fairSign : Measure ℝ)).real
    (largeEvent θ ×ˢ signHalf b) = _
  rw [measureReal_prod_prod, largeEvent_prob, signHalf_prob]
  ring

theorem selectedSite_null (θ : ℝ) (b : Bool) :
    (signedPD : Measure SignedProfile) (frontier (selectedSite θ b)) = 0 := by
  have he : selectedSite θ b = (Prod.fst ⁻¹' largeEvent θ) ∩ (Prod.snd ⁻¹' signHalf b) := rfl
  rw [he]
  apply nullBoundary_inter
  · apply measure_mono_null (continuous_fst.frontier_preimage_subset _)
    rw [show (Prod.fst ⁻¹' frontier (largeEvent θ) : Set SignedProfile) =
      frontier (largeEvent θ) ×ˢ Set.univ by ext; simp]
    change ((pdLaw : Measure Profile).prod (fairSign : Measure ℝ)) _ = _
    rw [Measure.prod_prod, largeEvent_null, zero_mul]
  · apply measure_mono_null (continuous_snd.frontier_preimage_subset _)
    rw [show (Prod.snd ⁻¹' frontier (signHalf b) : Set SignedProfile) =
      Set.univ ×ˢ frontier (signHalf b) by ext; simp]
    change ((pdLaw : Measure Profile).prod (fairSign : Measure ℝ)) _ = _
    rw [Measure.prod_prod, signHalf_null, mul_zero]

end
end AffineElliott
end
