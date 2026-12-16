module

public import AffineElliott.MarkedLaw

/-! # Integrability for arbitrary subclasses of the weighted tests -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LimitLaw
open MeasureTheory ErdosGRH
open Chowla (Signal)
open Chowla.Direct (NativeWord)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {T : Slice Ω} {P j : ℕ} {q : ℝ} {M : (ℤ → ℂ) → Prop}

def classValues (M : (ℤ → ℂ) → Prop) (P : ℕ) (x : ℕ → ℂ) : Set ℝ :=
  insert 0 {r | ∃ w, M w ∧ ‖(range P).expect fun v => x v * w v‖ = r}

theorem class_bdd (hm : ∀ w, M w → NativeWord j q w) (P : ℕ) (x : ℕ → ℂ) :
    BddAbove (classValues M P x) := by
  refine ⟨(∑ v ∈ range P, ‖x v‖) / P,?_⟩
  rintro _ (rfl|⟨w,hw,rfl⟩)
  · exact div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
  rw [expect_eq_sum_div_card,card_range,norm_div,Complex.norm_natCast]
  refine div_le_div_of_nonneg_right (norm_sum_le_of_le _ fun v _ => ?_) (by positivity)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((hm w hw).bound v)

/-- Pointwise supremum over an arbitrary, possibly uncountable class.
Measurability follows from lower semicontinuity on the space of input words. -/
theorem lower_class (hm : ∀ w, M w → NativeWord j q w) (P : ℕ) :
    LowerSemicontinuous (fun x : ℕ → ℂ => sSup (classValues M P x)) := by
  intro x a ha
  obtain ⟨b,hb,hab⟩ := exists_lt_of_lt_csSup
    (show (classValues M P x).Nonempty from ⟨_,Set.mem_insert ..⟩) ha
  rcases hb with rfl|⟨w,hw,rfl⟩
  · exact Eventually.of_forall fun y =>
      hab.trans_le (le_csSup (class_bdd hm P y) (Set.mem_insert ..))
  have hc : Continuous (fun y : ℕ → ℂ => ‖(range P).expect fun v => y v * w v‖) := by
    simp_rw [expect_eq_sum_div_card]
    fun_prop
  filter_upwards [(hc.tendsto x).eventually_const_lt hab] with y hy
  exact hy.trans_le (le_csSup (class_bdd hm P y) (Or.inr ⟨w,hw,rfl⟩))

def markedClass (M : (ℤ → ℂ) → Prop) (T : Slice Ω) (P : ℕ) (y : Ω) :=
  sSup (classValues M P fun v => (weight T P v y:ℂ) * T.letter v y)

theorem markedClass_bounds (hm : ∀ w, M w → NativeWord j q w)
    (T : Slice Ω) (P : ℕ) (y : Ω) :
    0 ≤ markedClass M T P y ∧ markedClass M T P y ≤ sSup (correlations T P j q y) := by
  refine ⟨le_csSup (class_bdd hm P _) (Set.mem_insert ..),
    csSup_le_csSup (class_bdd (M:=NativeWord j q) (j:=j) (q:=q) (fun _ => id) P
        (fun v => (weight T P v y:ℂ) * T.letter v y)) ⟨_,Set.mem_insert ..⟩ ?_⟩
  rintro _ (rfl|⟨w,hw,rfl⟩)
  · exact Set.mem_insert ..
  exact Or.inr ⟨w,hm w hw,rfl⟩

theorem markedClass_integrable (hm : ∀ w, M w → NativeWord j q w)
    (he : Estimates μ T P (weight T P)) (hP : 0 < P) :
    Integrable (markedClass M T P) μ := by
  have hm' : Measurable (markedClass M T P) :=
    (lower_class hm P).measurable.comp
      (Measurable.of_eval (f:=fun y v => (weight T P v y:ℂ) * T.letter v y)
        fun v => (Complex.continuous_ofReal.measurable.comp
          ((he.measurable v).mono (field_le T ∅) le_rfl)).mul (T.coord v))
  refine ((he.int j q).div_const (P:ℝ)).mono' hm'.aestronglyMeasurable ?_
  filter_upwards with y
  obtain ⟨hn,hb⟩ := markedClass_bounds hm T P y
  rw [Real.norm_of_nonneg hn]
  rwa [normalized T hP] at hb

end LimitLaw

end
end AffineElliott
end
