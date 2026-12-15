module

public import AffineElliott.CylinderTests

/-! # A convergence criterion for random vectors tested one coordinate at a time -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory TopologicalSpace
open scoped NNReal ENNReal

variable {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {k : ℕ} {ι D : Type} {l : Filter D}
  {μ : D → ProbabilityMeasure (Fin k → E)} {ν : ProbabilityMeasure (Fin k → E)}

def CylinderLimit (μ : D → ProbabilityMeasure (Fin k → E)) (l : Filter D)
    (ν : ProbabilityMeasure (Fin k → E)) : Prop :=
  ∀ B : Fin k → Probe E,
    Tendsto (fun i => ∫ x, cylinder B x ∂(μ i : Measure (Fin k → E)))
      l (𝓝 (∫ x, cylinder B x ∂(ν : Measure (Fin k → E))))

theorem window_tendsto (h : CylinderLimit μ l ν) (A : ι → Fin k → Probe E)
    (s : Finset ι) (B : Fin k → Probe E) :
    Tendsto (fun i => windowMean A s B (μ i)) l (𝓝 (windowMean A s B ν)) := by
  induction s using Finset.induction_on generalizing B with
  | empty => simpa [windowMean, uncovered] using h B
  | @insert i s hi ih =>
    simp_rw [window_insert A hi]
    exact (ih _).sub (ih _)

theorem cover_tendsto (h : CylinderLimit μ l ν) (A : ι → Fin k → Probe E)
    (s : Finset ι) :
    Tendsto (fun i => ∫ x, 1-uncovered A s x ∂(μ i : Measure (Fin k → E)))
      l (𝓝 (∫ x, 1-uncovered A s x ∂(ν : Measure (Fin k → E)))) := by
  have he (m : ProbabilityMeasure (Fin k → E)) :
      (∫ x, 1-uncovered A s x ∂(m : Measure (Fin k → E))) =
        1-windowMean A s (fun _ => unitProbe E) m := by
    rw [integral_sub (integrable_const _) (probe_integrable m (uncovered_continuous _ _)
      (uncovered_bound _ _))]
    simp [windowMean, cylinder, unitProbe]
  simp_rw [he]
  exact tendsto_const_nhds.sub (window_tendsto h A s _)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem cylinder_sandwich {C G : Set (Fin k → E)} (hc : IsCompact C) (hg : IsOpen G)
    (hcg : C ⊆ G) :
    ∃ (A : C → Fin k → Probe E) (s : Finset C), ∀ x,
      C.indicator (1 : (Fin k → E) → ℝ) x ≤ 1-uncovered A s x ∧
      1-uncovered A s x ≤ G.indicator (1 : (Fin k → E) → ℝ) x := by
  choose r hr hs using fun z : C => Metric.isOpen_iff.mp hg _ (hcg z.property)
  obtain ⟨s,h⟩ := hc.elim_finite_subcover
    (fun z : C => Metric.ball (z:Fin k → E) (r z/2)) (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (half_pos (hr _))⟩)
  let A (z : C) (j : Fin k) := ballProbe (z.val j) (r z) (hr z)
  refine ⟨A,s,fun x => ?_⟩
  have hb := uncovered_bound A s x
  constructor
  · by_cases hx : x ∈ C
    · obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (h hx)
      obtain ⟨hmem,hin⟩ := Set.mem_iUnion.mp hz
      have he : uncovered A s x = 0 :=
        prod_eq_zero hmem (sub_eq_zero.mpr (cylinder_on _ _ (hr z) hin).symm)
      simp [hx,he]
    rw [Set.indicator_of_notMem hx]
    exact sub_nonneg.mpr hb.2
  · by_cases hx : x ∈ G
    · rw [Set.indicator_of_mem hx]
      exact sub_le_self _ hb.1
    have he : uncovered A s x = 1 := prod_eq_one fun z _ => by
      have ho : x ∉ Metric.ball (z:Fin k → E) (r z) := fun ht => hx (hs z ht)
      exact sub_eq_self.mpr (cylinder_off _ _ (hr z) ho)
    simp [he,hx]

/-- Bounded Lipschitz products determine weak convergence, with no compactness assumption
on the state space beyond completeness and separability. -/
theorem cylinder_limit [CompleteSpace E] [l.IsCountablyGenerated] (h : CylinderLimit μ l ν) :
    Tendsto μ l (𝓝 ν) := by
  rcases l.eq_or_neBot with rfl|hl
  · simp
  apply tendsto_of_forall_isOpen_le_liminf
  intro G hG
  refine (le_liminf_iff (isCoboundedUnder_ge_of_le (x := 1) l (by simp))
    (by isBoundedDefault)).mpr (fun r hr => ?_)
  have hr' : (r : ℝ≥0∞) < (ν : Measure (Fin k → E)) G := by
    simpa using (ENNReal.coe_lt_coe.mpr hr)
  obtain ⟨C,hcg,hc,hrc⟩ := hG.exists_lt_isCompact hr'
  obtain ⟨A,s,hs⟩ := cylinder_sandwich hc hG hcg
  have hi (m : ProbabilityMeasure (Fin k → E)) :
      Integrable (fun x => 1 - uncovered A s x) (m : Measure (Fin k → E)) :=
    (integrable_const _).sub (probe_integrable m (uncovered_continuous _ _) (uncovered_bound _ _))
  have hlow : (r:ℝ) < ∫ x, 1-uncovered A s x ∂(ν : Measure (Fin k → E)) := by
    have hh : (r:ℝ) < (ν : Measure (Fin k → E)).real C := by
      simpa [measureReal_def] using
        (ENNReal.toReal_lt_toReal (by simp) (measure_ne_top _ _)).mpr hrc
    rw [← integral_indicator_one hc.measurableSet] at hh
    exact hh.trans_le (integral_mono ((integrable_const _).indicator hc.measurableSet)
      (hi ν) (fun x => (hs x).1))
  filter_upwards [(cover_tendsto h A s).eventually (lt_mem_nhds hlow)] with i hi'
  apply NNReal.coe_lt_coe.mp
  change (r:ℝ) < (μ i : Measure (Fin k → E)).real G
  rw [← integral_indicator_one hG.measurableSet]
  exact lt_of_lt_of_le hi' (integral_mono (hi (μ i))
    ((integrable_const _).indicator hG.measurableSet) (fun x => (hs x).2))

end
end AffineElliott
end
