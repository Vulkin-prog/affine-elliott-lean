module

public import AffineElliott.PDPartition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Dickman's integral equation directly from the largest stick -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory

def topMass (x : Profile) : ℝ := x 0

theorem topMass_lip : RLip 1 topMass := fun x y => by
  rw [one_mul]
  exact profile_coord x y 0

@[fun_prop] theorem topMass_continuous : Continuous topMass := topMass_lip.cont

theorem topMass_stick (u : ℝ) (x : Profile) :
    topMass (stick u x) = max u ((1-u)*topMass x) := rfl

theorem topMass_range (ω : Breaks) : topMass (pd ω) ∈ unitInterval := by
  constructor
  · rw [pd_unfold, topMass_stick]
    exact (ω 0).property.1.trans (le_max_left _ _)
  have h : |topMass (pd ω)| ≤ ‖pd ω‖ := lp.norm_apply_le_norm (by simp) (pd ω) 0
  exact (le_abs_self _).trans (h.trans (pd_bound _))

def topTest (t : ℝ) (x : Profile) : ℝ := if t * topMass x ≤ 1 then 1 else 0

/-- The Dickman function, extended by one to negative arguments. -/
def dickman (t : ℝ) := pdMean (topTest t)

theorem topTest_measurable (t : ℝ) : Measurable (topTest t) :=
  Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_const

theorem dickman_measure (t : ℝ) : dickman t =
    uniforms.real {ω | t * topMass (pd ω) ≤ 1} := by
  rw [← integral_indicator_one
    (show MeasurableSet {ω | t * topMass (pd ω) ≤ 1} by
      exact measurableSet_le (by fun_prop) measurable_const)]
  simp [dickman, pdMean, topTest, Set.indicator]

theorem dickman_antitone : Antitone dickman := by
  intro t s h
  rw [dickman_measure, dickman_measure]
  exact measureReal_mono fun ω hω =>
    le_trans (mul_le_mul_of_nonneg_right h (topMass_range ω).1) hω

theorem dickman_one {t : ℝ} (ht : t ≤ 1) : dickman t = 1 := by
  have he : {ω | t * topMass (pd ω) ≤ 1} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    exact (mul_le_of_le_one_left (topMass_range ω).1 ht).trans (topMass_range ω).2
  rw [dickman_measure, he, probReal_univ]

theorem dickman_step {t : ℝ} (ht : 1 ≤ t) (u : ℝ) :
    pdMean (topTest t ∘ stick u) =
      {v | v ≤ 1/t}.indicator (fun v => dickman (t - t*v)) u := by
  have hp := zero_lt_one.trans_le ht
  by_cases h : u ≤ 1/t
  · rw [Set.indicator_of_mem (show u ∈ {v | v ≤ 1/t} from h)]
    have he : topTest t ∘ stick u = topTest (t-t*u) := by
      funext x
      have hu : t*u ≤ 1 := (mul_comm _ _).le.trans ((le_div_iff₀ hp).mp h)
      simp only [Function.comp_apply, topTest, topMass_stick, mul_max_of_nonneg _ _ hp.le,
        max_le_iff, hu, true_and, ← mul_assoc, mul_sub, mul_one]
    rw [he]
    rfl
  · rw [Set.indicator_of_notMem (show u ∉ {v | v ≤ 1/t} from h)]
    have hu : ¬ t*u ≤ 1 := by rw [mul_comm]; exact mt (le_div_iff₀ hp).mpr h
    simp [pdMean, topTest, topMass_stick, mul_max_of_nonneg _ _ hp.le, max_le_iff, hu]

theorem dickman_integral {t : ℝ} (ht : 1 ≤ t) :
    t * dickman t = ∫ s in t-1..t, dickman s := by
  have hp := zero_lt_one.trans_le ht
  have hu : 1/t ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hp).mpr ht⟩
  have hr := pdMean_rec (topTest_measurable t) (C := 1) (fun x _ => by
    unfold topTest
    split <;> norm_num)
  simp_rw [dickman_step ht] at hr
  rw [intervalIntegral.integral_indicator hu] at hr
  rw [dickman, hr, ← smul_eq_mul, intervalIntegral.smul_integral_comp_sub_mul,
    mul_div_cancel₀ _ hp.ne', mul_zero, sub_zero]

end
end AffineElliott
end
