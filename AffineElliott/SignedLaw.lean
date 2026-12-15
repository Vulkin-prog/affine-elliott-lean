module

public import AffineElliott.ProductCriterion
public import AffineElliott.Billingsley

/-! # Finite empirical distributions and independent fair signs on ranked profiles -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory
open scoped ENNReal

variable {D E : Type} [MeasurableSpace E]

/-- Sample a finite index set uniformly, keeping every repeated value. The fallback
point only serves to extend the definition to an empty index set. -/
def sampleLaw (s : Finset D) (v : D → E) (z : E) : ProbabilityMeasure E :=
  if h : s.Nonempty then
    ⟨(s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, Measure.dirac (v i), by
      constructor
      rw [smul_apply, sum_apply]
      have hc : (s.card:ℝ≥0∞) ≠ 0 := by exact_mod_cast h.card_pos.ne'
      simp [ENNReal.inv_mul_cancel hc]⟩
  else ⟨Measure.dirac z, inferInstance⟩

theorem sampleLaw_integral [MeasurableSingletonClass E] {s : Finset D} (hs : s.Nonempty)
    (v : D → E) (z : E) (f : E → ℝ) :
    ∫ x, f x ∂(sampleLaw s v z : Measure E) = (∑ i ∈ s, f (v i)) / s.card := by
  unfold sampleLaw
  erw [dite_eq_left hs]
  change (∫ x, f x ∂(s.card:ℝ≥0∞)⁻¹ • ∑ i ∈ s, Measure.dirac (v i)) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp [div_eq_inv_mul]

theorem sampleLaw_event {s : Finset D} (hs : s.Nonempty)
    (v : D → E) (z : E) {U : Set E} (hU : MeasurableSet U) :
    (sampleLaw s v z : Measure E).real U =
      ((s.filter fun i => v i ∈ U).card : ℝ) / s.card := by
  unfold sampleLaw
  erw [dite_eq_left hs]
  rw [measureReal_def]
  change (( (s.card:ℝ≥0∞)⁻¹ • ∑ i ∈ s, Measure.dirac (v i) : Measure E) U).toReal = _
  rw [smul_apply, sum_apply]
  simp only [Measure.dirac_apply' _ hU, smul_eq_mul, Set.indicator_apply, Pi.one_apply,
    ← sum_filter, sum_const, nsmul_eq_mul, mul_one, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]

def signReal (b : Bool) : ℝ := if b then -1 else 1

abbrev SignedProfile := Profile × ℝ

def fairSign : ProbabilityMeasure ℝ := sampleLaw univ signReal 1

def signedPD : ProbabilityMeasure SignedProfile := pdLaw.prod fairSign

def jointPD (k : ℕ) : ProbabilityMeasure (Fin k → SignedProfile) :=
  ProbabilityMeasure.pi (fun _ => signedPD)

def fairTest (A : Probe SignedProfile) (x : Profile) :=
  (∑ b, A.test (x,signReal b)) / 2

theorem fairTest_abs (A : Probe SignedProfile) (x : Profile) : |fairTest A x| ≤ 1 := by
  rw [fairTest, Fintype.sum_bool, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  exact (abs_add_le _ _).trans ((add_le_add (A.abs _) (A.abs _)).trans_eq (by norm_num))

theorem fairTest_lip (A : Probe SignedProfile) : RLip A.K (fairTest A) := by
  have h (x y : Profile) (s : ℝ) :
      |A.test (x,s) - A.test (y,s)| ≤ A.K * dist x y := by
    simpa [Prod.dist_eq, max_eq_left dist_nonneg] using A.lip (x,s) (y,s)
  intro x y
  rw [fairTest, fairTest, ← sub_div, Fintype.sum_bool, Fintype.sum_bool, add_sub_add_comm, abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2), div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  exact (abs_add_le _ _).trans ((add_le_add (h _ _ _) (h _ _ _)).trans_eq (by ring))

theorem signedPD_integral (A : Probe SignedProfile) :
    ∫ z, A.test z ∂(signedPD : Measure SignedProfile) = pdMean (fairTest A) := by
  have hi := probe_integrable signedPD A.lip.cont A.bounded
  change (∫ z, A.test z ∂(pdLaw : Measure Profile).prod (fairSign : Measure ℝ)) = _
  rw [integral_prod _ hi, pdMean_eq (fairTest_lip A).cont.measurable]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [fairSign]
  rw [sampleLaw_integral univ_nonempty]
  simp [fairTest]

theorem jointPD_integral {k : ℕ} (A : Fin k → Probe SignedProfile) :
    ∫ z, cylinder A z ∂(jointPD k : Measure (Fin k → SignedProfile)) =
      ∏ j, pdMean (fairTest (A j)) := by
  change (∫ z, ∏ j, (A j).test (z j) ∂Measure.pi (fun _ : Fin k =>
    (signedPD : Measure SignedProfile))) = _
  rw [integral_fintype_prod_eq_prod (fun j => (A j).test)]
  exact prod_congr rfl fun j _ => signedPD_integral _

end
end AffineElliott
end
