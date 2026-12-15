module

public import AffineElliott.ExponentialScore

/-! # A logarithmic penalty for optimizing over a finite dictionary -/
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
variable {u : ℕ → Ω → ℝ} {w : ℕ → ℂ} {t δ : ℝ} {P : ℕ} {D : Finset (ℕ → ℂ)}
  {d : ℕ} {Q : ℝ}

def linear (T : Slice Ω) (u : ℕ → Ω → ℝ) (P : ℕ) (w : ℕ → ℂ) (y : Ω) :=
  ∑ v ∈ range P, (u v y:ℂ) * (T.letter v y * w v)

def energy (u : ℕ → Ω → ℝ) (P : ℕ) (y : Ω) :=
  ∑ v ∈ range P, (u v y)^2

def total (u : ℕ → Ω → ℝ) (P : ℕ) (y : Ω) :=
  ∑ v ∈ range P, u v y

def mixture (T : Slice Ω) (u : ℕ → Ω → ℝ) (P : ℕ) (t : ℝ)
    (D : Finset (ℕ → ℂ)) (y : Ω) :=
  (∑ w ∈ D, score T u t w (range P) y) / D.card

theorem score_exp (T : Slice Ω) (u : ℕ → Ω → ℝ) (P : ℕ) (t : ℝ)
    (hw : ∀ v, ‖w v‖ ≤ 1) (y : Ω) :
    exp (t * (linear T u P w y).re - t^2/2*energy u P y) ≤ score T u t w (range P) y := by
  have he : t * (linear T u P w y).re - t^2/2*energy u P y =
      ∑ v ∈ range P, (projection T w v y * (t*u v y) - (t*u v y)^2/2) := by
    rw [linear,Complex.re_sum,energy,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,projection]
    ring
  rw [he,Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le)
    (fun v _ => chord (projection_le T hw v y) _)

theorem linear_le (T : Slice Ω) (u : ℕ → Ω → ℝ) (P : ℕ) (t : ℝ)
    (hD : ∀ w ∈ D, ∀ v, ‖w v‖ ≤ 1) (hw : w ∈ D) (y : Ω) :
    t * (linear T u P w y).re ≤
      log D.card + t^2/2*energy u P y + mixture T u P t D y := by
  have hc : (0:ℝ) < D.card := by exact_mod_cast card_pos.mpr (show D.Nonempty from ⟨w,hw⟩)
  let r := t * (linear T u P w y).re - t^2/2*energy u P y
  have h : exp (r-log D.card) ≤ mixture T u P t D y := by
    rw [exp_sub,exp_log hc,mixture]
    exact div_le_div_of_nonneg_right ((score_exp T u P t (hD w hw) y).trans
      (single_le_sum (f:=fun a => score T u t a (range P) y)
        (fun a ha => (score_bounds T u t (hD a ha) _ y).1) hw)) hc.le
  have hh := (add_one_le_exp _).trans h
  unfold r at hh
  linarith

theorem mixture_nonneg (T : Slice Ω) (u : ℕ → Ω → ℝ) (P : ℕ) (t : ℝ)
    (hD : ∀ w ∈ D, ∀ v, ‖w v‖ ≤ 1) (y : Ω) : 0 ≤ mixture T u P t D y :=
  div_nonneg (sum_nonneg fun a ha => (score_bounds T u t (hD a ha) _ y).1) (by positivity)

variable [IsFiniteMeasure μ]

theorem mixture_int (T : Slice Ω) (hu : ∀ v, Measurable[field T ∅] (u v))
    (P : ℕ) (t : ℝ) (hD : ∀ w ∈ D, ∀ v, ‖w v‖ ≤ 1) :
    Integrable (mixture T u P t D) μ :=
  (integrable_finsetSum _ (fun a ha => score_int T hu t (hD a ha) _)).div_const _

theorem Centered.mixture_eq (h : Centered μ T) (hu : ∀ v, Measurable[field T ∅] (u v))
    (P : ℕ) (t : ℝ) (hne : D.Nonempty) (hD : ∀ w ∈ D, ∀ v, ‖w v‖ ≤ 1) :
    (∫ y, mixture T u P t D y ∂μ) = μ.real Set.univ := by
  have hc : (0:ℝ) < D.card := by exact_mod_cast card_pos.mpr hne
  unfold mixture
  rw [integral_div,integral_finsetSum D (fun a ha => score_int T hu t (hD a ha) _)]
  rw [sum_congr rfl (g:=fun _ => μ.real Set.univ)
    (fun a ha => h.score_eq hu t (hD a ha) _),sum_const,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hc.ne'

end LimitLaw

end
end AffineElliott
end
