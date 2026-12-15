module

public import AffineElliott.LogSampling
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # From bounded moments to strict threshold tests -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LimitLaw
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ} {v : Ω → ℝ}

theorem polynomial_zero (hf : Integrable f μ) (hv : Measurable v)
    (hb : ∀ y, |v y| ≤ 1) (h : ∀ n : ℕ, (∫ y, f y * (v y:ℂ)^n ∂μ) = 0)
    (p : Polynomial ℝ) :
    Integrable (fun y => f y * Complex.ofReal (p.eval (v y))) μ ∧
      (∫ y, f y * Complex.ofReal (p.eval (v y)) ∂μ) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add,Complex.ofReal_add,mul_add]
    exact ⟨hp.1.add hq.1,by rw [integral_add hp.1 hq.1,hp.2,hq.2,add_zero]⟩
  | monomial n a =>
    have he (y) : f y * Complex.ofReal ((Polynomial.monomial n a).eval (v y)) =
        a * (f y * (v y:ℂ)^n) := by
      rw [Polynomial.eval_monomial,Complex.ofReal_mul,Complex.ofReal_pow]
      ring
    simp_rw [he]
    refine ⟨Integrable.const_mul (hf.mul_bdd (c:=1) ?_ ?_) _,by rw [integral_const_mul,h n,mul_zero]⟩
    · fun_prop
    · filter_upwards with y
      rw [norm_pow,Complex.norm_real,Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hb y)

def ramp (a : ℝ) (n : ℕ) (t : ℝ) := min 1 (max 0 ((n:ℝ)*(a-t)))

theorem approx_cut (a : ℝ) : ∃ p : ℕ → Polynomial ℝ, ∀ t : ℝ, |t| ≤ 1 →
    (∀ n, |(p n).eval t| ≤ 2) ∧
    Tendsto (fun n => (p n).eval t) atTop (𝓝 (if t < a then 1 else 0)) := by
  have h (n : ℕ) := exists_polynomial_near_of_continuousOn (-1) 1 (ramp a n)
    (by unfold ramp; fun_prop) (1/((n:ℝ)+1)) (by positivity)
  choose p hp using h
  refine ⟨p,fun t ht => ?_⟩
  have e (n) := hp n t (abs_le.mp ht)
  constructor
  · intro n
    have he := abs_lt.mp (e n)
    have hx : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    have hl : 0 ≤ ramp a n t := le_min zero_le_one (le_max_left ..)
    have hu : ramp a n t ≤ 1 := min_le_left ..
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have he : ∀ᶠ n in atTop, ramp a n t = (if t < a then 1 else 0) := by
      split_ifs with hat
      · filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
          (1/(a-t))] with n hn
        exact min_eq_left (((div_le_iff₀ (sub_pos.mpr hat)).mp hn).trans (le_max_right ..))
      · filter_upwards with n
        unfold ramp
        rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (sub_nonpos.mpr (le_of_not_gt hat))),min_eq_right zero_le_one]
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [he] with n hn
    rw [Real.dist_eq,← hn]
    exact (e n).le

/-- No regularity assumption on the distribution of v at the threshold. -/
theorem cut_zero (hf : Integrable f μ) (hv : Measurable v)
    (hb : ∀ y, |v y| ≤ 1) (h : ∀ n : ℕ, (∫ y, f y * (v y:ℂ)^n ∂μ) = 0)
    (a : ℝ) : (∫ y in {y | v y < a}, f y ∂μ) = 0 := by
  obtain ⟨p,hp⟩ := approx_cut a
  have he (n) := polynomial_zero hf hv hb h (p n)
  rw [← integral_indicator (measurableSet_lt hv measurable_const)]
  have hh := tendsto_integral_of_dominated_convergence
    (F:=fun n y => f y * Complex.ofReal ((p n).eval (v y)))
    (μ:=μ) (f:={y | v y < a}.indicator f) (fun y => ‖f y‖*2)
    (fun n => (he n).1.aestronglyMeasurable) (hf.norm.mul_const _)
    (fun n => Eventually.of_forall fun y => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hp _ (hb y)).1 n) (norm_nonneg _))
    (Eventually.of_forall fun y => by
      have ht := (Complex.continuous_ofReal.tendsto _).comp (hp _ (hb y)).2
      have h' := ht.const_mul (f y)
      by_cases ha : v y < a <;> simpa [Set.indicator,ha,Function.comp_def] using h')
  simp_rw [fun n => (he n).2] at hh
  exact tendsto_nhds_unique hh tendsto_const_nhds

end LimitLaw

end
end AffineElliott
end
