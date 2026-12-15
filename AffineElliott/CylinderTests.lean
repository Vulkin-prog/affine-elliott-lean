module

public import AffineElliott.PDLaw
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Products of bounded Lipschitz tests and finite unions of balls -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory

structure Probe (E : Type) [MetricSpace E] where
  test : E → ℝ
  K : ℝ
  nonneg : 0 ≤ K
  lip : RLip K test
  bounded : ∀ x, test x ∈ unitInterval

variable {E : Type} [MetricSpace E] {k : ℕ}

theorem Probe.abs (A : Probe E) (x : E) : |A.test x| ≤ 1 := by
  rw [abs_of_nonneg (A.bounded x).1]
  exact (A.bounded x).2

def unitProbe (E : Type) [MetricSpace E] : Probe E where
  test _ := 1
  K := 0
  nonneg := le_rfl
  lip _ _ := by simp
  bounded _ := ⟨zero_le_one, le_rfl⟩

def Probe.times (A B : Probe E) : Probe E where
  test x := A.test x * B.test x
  K := A.K+B.K
  nonneg := add_nonneg A.nonneg B.nonneg
  lip x y := by
    rw [show A.test x * B.test x - A.test y * B.test y =
        (A.test x-A.test y)*B.test x + A.test y*(B.test x-B.test y) by ring, add_mul A.K]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (B.abs x)).trans (A.lip _ _)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (A.abs y)).trans (B.lip _ _)
  bounded x := ⟨mul_nonneg (A.bounded _).1 (B.bounded _).1,
    (mul_le_of_le_one_right (A.bounded _).1 (B.bounded _).2).trans (A.bounded x).2⟩

def ballProbe (z : E) (r : ℝ) (hr : 0 < r) : Probe E where
  test x := max (min (2 - 2/r*dist x z) 1) 0
  K := 2/r
  nonneg := by positivity
  lip x y := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans
      (max_le ?_ ?_))
    · rw [show 2-2/r*dist x z-(2-2/r*dist y z) = 2/r*(dist y z-dist x z) by ring,
        abs_mul, abs_of_pos (by positivity : 0 < 2/r), abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ _) (by positivity)
    · rw [sub_self, abs_zero]
      positivity
  bounded x := ⟨le_max_right _ _,max_le (min_le_right _ _) zero_le_one⟩

def cylinder (A : Fin k → Probe E) (x : Fin k → E) := ∏ j, (A j).test (x j)

theorem cylinder_bound (A : Fin k → Probe E) (x : Fin k → E) : cylinder A x ∈ unitInterval :=
  ⟨prod_nonneg (fun i _ => ((A i).bounded _).1),
    prod_le_one₀ (fun i _ => ((A i).bounded _).1) (fun i _ => ((A i).bounded _).2)⟩

theorem cylinder_continuous (A : Fin k → Probe E) : Continuous (cylinder A) :=
  continuous_finsetProd _ fun i _ => (A i).lip.cont.comp (continuous_apply i)

theorem cylinder_on (z x : Fin k → E) {r : ℝ} (hr : 0 < r)
    (h : x ∈ Metric.ball z (r/2)) :
    cylinder (fun j => ballProbe (z j) r hr) x = 1 := by
  refine prod_eq_one fun j _ => ?_
  have hd := (dist_pi_lt_iff (half_pos hr)).mp (Metric.mem_ball.mp h) j
  have he : 1 ≤ 2-2/r*dist (x j) (z j) := by
    rw [div_mul_eq_mul_div, le_sub_comm, div_le_iff₀ hr]
    linarith
  simp only [ballProbe, min_eq_right he, max_eq_left zero_le_one]

theorem cylinder_off (z x : Fin k → E) {r : ℝ} (hr : 0 < r)
    (h : x ∉ Metric.ball z r) :
    cylinder (fun j => ballProbe (z j) r hr) x = 0 := by
  rw [Metric.mem_ball, dist_pi_lt_iff hr] at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  have he : 2-2/r*dist (x j) (z j) ≤ 0 := by
    rw [sub_nonpos, div_mul_eq_mul_div, le_div_iff₀ hr]
    linarith
  exact prod_eq_zero (mem_univ j) (max_eq_right (min_le_of_left_le he))

variable {ι : Type}

def uncovered (A : ι → Fin k → Probe E) (s : Finset ι) (x : Fin k → E) :=
  ∏ i ∈ s, (1 - cylinder (A i) x)

theorem uncovered_bound (A : ι → Fin k → Probe E) (s : Finset ι) (x : Fin k → E) :
    uncovered A s x ∈ unitInterval :=
  ⟨prod_nonneg fun _ _ => sub_nonneg.mpr (cylinder_bound _ x).2,
    prod_le_one₀ (fun _ _ => sub_nonneg.mpr (cylinder_bound _ x).2)
      (fun _ _ => sub_le_self _ (cylinder_bound _ x).1)⟩

theorem uncovered_continuous (A : ι → Fin k → Probe E) (s : Finset ι) :
    Continuous (uncovered A s) :=
  continuous_finsetProd _ fun i _ => continuous_const.sub (cylinder_continuous (A i))

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem probe_integrable {D : Type} [TopologicalSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] (μ : ProbabilityMeasure D) {f : D → ℝ} (hf : Continuous f)
    (h : ∀ x, f x ∈ unitInterval) : Integrable f (μ : Measure D) :=
  (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h x).1]
      exact (h x).2)

def windowMean (A : ι → Fin k → Probe E) (s : Finset ι) (B : Fin k → Probe E)
    (μ : ProbabilityMeasure (Fin k → E)) :=
  ∫ x, cylinder B x * uncovered A s x ∂(μ : Measure (Fin k → E))

theorem window_factor (A : ι → Fin k → Probe E) (s : Finset ι) (B : Fin k → Probe E)
    (μ : ProbabilityMeasure (Fin k → E)) :
    Integrable (fun x => cylinder B x * uncovered A s x) (μ : Measure (Fin k → E)) := by
  apply probe_integrable μ ((cylinder_continuous _).mul (uncovered_continuous _ _))
  intro x
  have h := cylinder_bound B x
  have h' := uncovered_bound A s x
  exact ⟨mul_nonneg h.1 h'.1,(mul_le_of_le_one_right h.1 h'.2).trans h.2⟩

theorem window_insert (A : ι → Fin k → Probe E) {s : Finset ι} {i : ι} (hi : i ∉ s)
    (B : Fin k → Probe E) (μ : ProbabilityMeasure (Fin k → E)) :
    windowMean A (insert i s) B μ =
      windowMean A s B μ - windowMean A s (fun j => (B j).times (A i j)) μ := by
  unfold windowMean
  rw [← integral_sub (window_factor _ _ _ _) (window_factor _ _ _ _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [uncovered, prod_insert hi, cylinder, Probe.times, prod_mul_distrib]
  ring

end
end AffineElliott
end
