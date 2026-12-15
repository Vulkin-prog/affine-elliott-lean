module

public import AffineElliott.WeightedPeak

/-! # Uniform integral estimate under two moment bounds -/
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

/-- The constants are sized for the unnormalized time slice (2P,5P]. -/
structure Estimates (μ : Measure Ω) (T : Slice Ω) (P : ℕ) (u : ℕ → Ω → ℝ) : Prop where
  measurable : ∀ v, Measurable[field T ∅] (u v)
  nonneg : ∀ v y, 0 ≤ u v y
  mass : μ.real Set.univ ≤ 3
  first_int : Integrable (total u P) μ
  second_int : Integrable (energy u P) μ
  first : (∫ y, total u P y ∂μ) ≤ 3 * P
  second : (∫ y, energy u P y ∂μ) ≤ 3 * P * (1 + 16 * log P)

variable [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem Estimates.int (h : Estimates μ T P u) (d : ℕ) (Q : ℝ) :
    Integrable (maximum T u d Q P) μ := by
  refine h.first_int.mono' (maximum_measurable T h.measurable d Q P).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (show 0 ≤ maximum T u d Q P y from peak_nonneg ..)]
  apply csSup_le ⟨_,Set.mem_insert ..⟩
  rintro _ (rfl|⟨w,hw,rfl⟩)
  · exact sum_nonneg fun _ _ => h.nonneg ..
  refine norm_sum_le_of_le _ fun v _ => ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (h.nonneg v y)]
  exact (mul_le_of_le_one_right (mul_nonneg (h.nonneg v y) (norm_nonneg _)) (hw.bound v)).trans
    (mul_le_of_le_one_right (h.nonneg v y) (T.disk ..))

theorem Centered.bound (hc : Centered μ T) (h : Estimates μ T P u)
    (hD : Dictionary d Q P δ D) (hδ : 0 < δ) (ht : 0 < t) :
    t * (∫ y, maximum T u d Q P y ∂μ) ≤
      3 * log D.card + t^2/2 * (3*P*(1+16*log P)) + 3 + (t*δ)*(3*P) := by
  have h₀ := integrable_const (μ:=μ) (log D.card)
  have h₁ := h.second_int.const_mul (t^2/2)
  have h₂ := mixture_int (μ:=μ) T h.measurable P t hD.2.1
  have h₃ := h.first_int.const_mul (t*δ)
  have hh := integral_mono ((h.int d Q).const_mul t) (((h₀.add h₁).add h₂).add h₃)
    (hD.maximum_le T h.nonneg ht hδ)
  rw [integral_const_mul,integral_add' ((h₀.add h₁).add h₂) h₃,integral_add' (h₀.add h₁) h₂,
    integral_add' h₀ h₁,integral_const,smul_eq_mul,integral_const_mul,
    hc.mixture_eq h.measurable P t hD.1 hD.2.1,integral_const_mul] at hh
  have hl := Real.log_nonneg (show (1:ℝ) ≤ D.card by exact_mod_cast card_pos.mpr hD.1)
  exact hh.trans (by gcongr; all_goals first | exact h.mass | exact h.first | exact h.second)

def average (μ : Measure Ω) (T : Slice Ω) (u : ℕ → Ω → ℝ) (d : ℕ) (Q : ℝ) (P : ℕ) :=
  ∫ y, maximum T u d Q P y / P ∂μ

theorem Centered.estimate (hc : Centered μ T) (h : Estimates μ T P u)
    (hP : 0 < P) (hl : 1 ≤ log P)
    (hD : Dictionary d Q P δ D) (hδ : 0 < δ) {C : ℝ} (hC : log D.card ≤ C * log P) :
    average μ T u d Q P ≤ (3*C+29) * (log P / √P) + 3*δ := by
  have hp : 0 < (P:ℝ) := by exact_mod_cast hP
  have hr : 0 < √(P:ℝ) := by positivity
  have hh := hc.bound h hD hδ (by positivity : 0 < 1 / √(P:ℝ))
  have he : (1/√(P:ℝ))^2/2 * (3*P*(1+16*log P)) = 3/2*(1+16*log P) := by
    rw [div_pow,Real.sq_sqrt hp.le]
    field_simp
  have h' : (1/√(P:ℝ)*δ)*(3*P) = 3*δ*√P := by
    field_simp
    rw [sq_sqrt hp.le]
  rw [he,h'] at hh
  rw [average,integral_div,div_le_iff₀ hp]
  apply le_of_mul_le_mul_left _ (show 0 < 1 / √(P:ℝ) by positivity)
  rw [show 1/√(P:ℝ) * (((3*C+29) * (log P / √P) + 3*δ)*P) =
      (3*C+29)*log P + 3*δ*√P by
        field_simp
        rw [sq_sqrt hp.le]
        ring]
  linarith

/-- Uniformity also in the underlying measure space and in the weights. -/
theorem uniform_average (hd : 1 ≤ d) (hQ : 0 ≤ Q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ P : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsFiniteMeasure μ] {T : Slice Ω} {u : ℕ → Ω → ℝ},
      Centered μ T → Estimates μ T P u → |average μ T u d Q P| < ε := by
  have hd' : 0 < ε/6 := by positivity
  obtain ⟨C,_,he⟩ := dictionary_exists hd hQ hd'
  have hs : Tendsto (fun P : ℕ => (3*C+29) * (log P / √P)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
    simpa only [Real.sqrt_eq_rpow,Function.comp_def,mul_zero] using
      (h.comp tendsto_natCast_atTop_atTop).const_mul (3*C+29)
  have hl : Tendsto (fun P : ℕ => log P) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,he,hl.eventually_ge_atTop 1,
    hs.eventually_lt_const (half_pos hε)] with P hP hD hl' hs'
  intro Ω _ μ _ T u hc h
  obtain ⟨D,hD,hC⟩ := hD
  have hh : 0 ≤ average μ T u d Q P :=
    integral_nonneg (fun _ => div_nonneg (peak_nonneg ..) (by positivity))
  rw [abs_of_nonneg hh]
  exact (hc.estimate h hP hl' hD hd' hC).trans_lt (by linarith)

end LimitLaw

end
end AffineElliott
end
