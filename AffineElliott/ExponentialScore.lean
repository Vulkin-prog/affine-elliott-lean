module

public import AffineElliott.Recovery
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # An exponential estimate for a fixed word without independence -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LimitLaw
open MeasureTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {T : Slice Ω} {A B : Set ℚ} {U V : Set Ω} {q : ℚ} {k : ℕ}
  {j : Fin k → ℚ} {c : Fin k → Bool} {f : Ω → ℂ}

variable {u : ℕ → Ω → ℝ} {w : ℕ → ℂ} {t : ℝ} {P : ℕ}

/-- The linear majorant remains valid for every argument x.
This permits very large weights on a sparse set of residues. -/
theorem chord {a : ℝ} (ha : |a| ≤ 1) (x : ℝ) :
    exp (a*x - x^2/2) ≤ 1 + a*tanh x := by
  have he : exp (a*x) ≤ (1 + a*tanh x)*cosh x := by
    apply (exp_mul_le_cosh_add_mul_sinh ha x).trans_eq
    rw [add_mul,one_mul,tanh_eq_sinh_div_cosh,mul_assoc,div_mul_cancel₀ _ (cosh_pos _).ne']
  have hp : 0 ≤ 1 + a*tanh x := by
    exact nonneg_of_mul_nonneg_left ((exp_pos _).le.trans he) (cosh_pos x)
  rw [exp_sub,div_le_iff₀ (exp_pos _)]
  exact he.trans (mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq _) hp)

theorem measurable_tanh : Measurable tanh := by
  simp_rw [show tanh = (fun x => sinh x / cosh x) from funext tanh_eq_sinh_div_cosh]
  exact continuous_sinh.measurable.div continuous_cosh.measurable

def projection (T : Slice Ω) (w : ℕ → ℂ) (v : ℕ) (y : Ω) :=
  (T.letter v y * w v).re

def tilt (T : Slice Ω) (u : ℕ → Ω → ℝ) (t : ℝ) (w : ℕ → ℂ) (v : ℕ) (y : Ω) :=
  1 + projection T w v y * tanh (t*u v y)

def score (T : Slice Ω) (u : ℕ → Ω → ℝ) (t : ℝ) (w : ℕ → ℂ)
    (L : Finset ℕ) (y : Ω) := ∏ v ∈ L, tilt T u t w v y

theorem projection_le (T : Slice Ω) (hw : ∀ v, ‖w v‖ ≤ 1) (v : ℕ) (y : Ω) :
    |projection T w v y| ≤ 1 := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (T.disk ..)).trans (hw v)

theorem tilt_bounds (T : Slice Ω) (u : ℕ → Ω → ℝ) (t : ℝ)
    (hw : ∀ v, ‖w v‖ ≤ 1) (v : ℕ) (y : Ω) :
    0 ≤ tilt T u t w v y ∧ tilt T u t w v y ≤ 2 := by
  have hh : |projection T w v y * tanh (t*u v y)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (projection_le _ hw _ _)).trans (abs_tanh_lt_one _).le
  unfold tilt
  constructor <;> linarith [abs_le.mp hh]

theorem score_bounds (T : Slice Ω) (u : ℕ → Ω → ℝ) (t : ℝ)
    (hw : ∀ v, ‖w v‖ ≤ 1) (L : Finset ℕ) (y : Ω) :
    0 ≤ score T u t w L y ∧ score T u t w L y ≤ 2 ^ L.card := by
  have h (v : ℕ) := tilt_bounds T u t hw v y
  refine ⟨prod_nonneg (fun v _ => (h v).1),?_⟩
  exact (Finset.prod_le_prod₀ (fun v _ => (h v).1) (fun v _ => (h v).2)).trans_eq
    (by rw [prod_const])

theorem score_measurable (T : Slice Ω) (hu : ∀ v, Measurable[field T ∅] (u v))
    (t : ℝ) (w : ℕ → ℂ) (L : Finset ℕ) (hL : ∀ v ∈ L, (v:ℚ) ∈ A) :
    Measurable[field T A] (score T u t w L) := by
  apply Finset.measurable_prod (f:=tilt T u t w)
  intro v hv
  have hv' := (hu v).mono (field_mono T (Set.empty_subset A)) le_rfl
  exact measurable_const.add (((visible_letter T (hL _ hv)).mul_const _).re.mul
    (measurable_tanh.comp (measurable_const.mul hv')))

variable [IsFiniteMeasure μ]

theorem score_int (T : Slice Ω) (hu : ∀ v, Measurable[field T ∅] (u v))
    (t : ℝ) (hw : ∀ v, ‖w v‖ ≤ 1) (L : Finset ℕ) :
    Integrable (score T u t w L) μ := by
  have hm := (score_measurable T hu t w L (fun _ _ => Set.mem_univ _)).mono
    (field_le _ _) le_rfl
  refine (integrable_const (μ:=μ) (2 ^ L.card:ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with y
  obtain ⟨h,h'⟩ := score_bounds T u t hw L y
  rwa [Real.norm_of_nonneg h]

theorem Centered.insertion (h : Centered μ T)
    (hu : ∀ v, Measurable[field T ∅] (u v))
    (t : ℝ) (hw : ∀ v, ‖w v‖ ≤ 1) {v : ℕ} {L : Finset ℕ} (hv : v ∉ L) :
    (∫ y, score T u t w (insert v L) y ∂μ) = ∫ y, score T u t w L y ∂μ := by
  let r := score T u t w L
  let b (y) := tanh (t*u v y) * r y
  let g (y) := w v * (b y:ℂ)
  let A := ({(v:ℚ)}ᶜ : Set ℚ)
  have hr : Measurable[field T A] r := score_measurable T hu t w L (by
    intro i hi he
    have hie : i = v := by exact_mod_cast (show (i:ℚ) = v from he)
    exact hv (hie ▸ hi))
  have hb : Measurable[field T A] b :=
    (measurable_tanh.comp (measurable_const.mul ((hu v).mono
      (field_mono T (Set.empty_subset A)) le_rfl))).mul hr
  have hg : Measurable[field T A] g :=
    measurable_const.mul (Complex.continuous_ofReal.measurable.comp hb)
  have hi : Integrable (fun y => T.letter v y * g y) μ := by
    refine (coord_int T v).mul_bdd (c:=2 ^ L.card)
      (hg.mono (field_le T A) le_rfl).aestronglyMeasurable ?_
    filter_upwards with y
    have hr' : |r y| ≤ 2^L.card := by
      rw [abs_of_nonneg (score_bounds T u t hw L y).1]
      exact (score_bounds T u t hw L y).2
    rw [show g y = w v * Complex.ofReal (b y) from rfl,norm_mul,Complex.norm_real,
      Real.norm_eq_abs]
    apply (mul_le_of_le_one_left (abs_nonneg _) (hw v)).trans
    rw [show b y = tanh (t*u v y) * r y from rfl,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_tanh_lt_one _).le).trans hr'
  have he : (∫ y, (T.letter v y * g y).re ∂μ) = 0 := by
    exact (integral_re hi).trans (by rw [h.integral v hg hi]; rfl)
  have hid (y) : score T u t w (insert v L) y = r y + (T.letter v y * g y).re := by
    change (∏ a ∈ insert v L, tilt T u t w a y) = _
    rw [prod_insert hv]
    change tilt T u t w v y * r y = _
    unfold g b tilt projection
    rw [← mul_assoc (T.letter v y),Complex.mul_re (T.letter v y * w v),Complex.ofReal_re,Complex.ofReal_im]
    ring
  simp_rw [hid]
  have hir : Integrable (fun y => (T.letter v y * g y).re) μ := hi.re
  have hri : Integrable r μ := score_int T hu t hw L
  rw [integral_add hri hir,he,add_zero]

theorem Centered.score_eq (h : Centered μ T) (hu : ∀ v, Measurable[field T ∅] (u v))
    (t : ℝ) (hw : ∀ v, ‖w v‖ ≤ 1) (L : Finset ℕ) :
    (∫ y, score T u t w L y ∂μ) = μ.real Set.univ := by
  induction L using Finset.induction_on with
  | empty => simp [score]
  | @insert v L hv ih => exact (h.insertion hu t hw hv).trans ih

end LimitLaw

end
end AffineElliott
end
