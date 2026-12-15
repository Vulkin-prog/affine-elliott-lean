module

public import AffineElliott.ArrayLaw

/-! # Conditional orthogonality of products at distinct rational sites -/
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

variable [IsFiniteMeasure μ]

theorem turn_int (T : Slice Ω) (q : ℚ) (b : Bool) :
    Integrable (fun y => turn b (T.letter q y)) μ := by
  apply (integrable_const (μ:=μ) (1:ℝ)).mono'
    (measurable_turn (T.coord q) b).aestronglyMeasurable
  filter_upwards with y
  rw [norm_turn]
  exact T.disk ..

theorem Centered.mean (h : Centered μ T) (q : ℚ) (b : Bool) :
    μ[fun y => turn b (T.letter q y) | field T {q}ᶜ] =ᵐ[μ] 0 := by
  apply conditional_zero (turn_int ..)
  intro U hu
  cases b
  · exact h q U hu
  · simp only [turn,ite_true,integral_conj,h q U hu,map_zero]

theorem Centered.pull (h : Centered μ T) (q : ℚ) (b : Bool)
    (hf : Measurable[field T {q}ᶜ] f)
    (hi : Integrable (fun y => turn b (T.letter q y) * f y) μ) :
    μ[fun y => turn b (T.letter q y) * f y | field T {q}ᶜ] =ᵐ[μ] 0 := by
  have hh := condExp_bilin_of_aestronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ)
    hf.aestronglyMeasurable hi (turn_int T q b)
  refine hh.trans ?_
  filter_upwards [h.mean q b] with y hy
  change μ[fun y => turn b (T.letter q y) | field T {q}ᶜ] y * f y = 0
  rw [hy,Pi.zero_apply,zero_mul]

theorem Centered.integral (h : Centered μ T) (q : ℚ)
    (hf : Measurable[field T {q}ᶜ] f)
    (hi : Integrable (fun y => T.letter q y * f y) μ) :
    (∫ y, T.letter q y * f y ∂μ) = 0 := by
  rw [← integral_condExp (field_le T {q}ᶜ)]
  exact (integral_congr_ae (h.pull q false hf hi)).trans (by simp)

theorem Centered.with_product (h : Centered μ T) (hq : q ∉ A) (b : Bool)
    (hj : ∀ r, j r ≠ q) (c : Fin k → Bool) :
    μ[fun y => turn b (T.letter q y) * product T j c y | field T A] =ᵐ[μ] 0 := by
  have hp : Measurable[field T {q}ᶜ] (product T j c) :=
    univ.measurable_prod (f:=fun r y => turn (c r) (T.letter (j r) y))
      (fun r _ => measurable_turn (m:=field T {q}ᶜ) (visible_letter T (show j r ∈ ({q}ᶜ : Set ℚ) from hj r)) _)
  have he := h.pull q b hp (prod_int (turn_int T q b) T j c)
  have hl : field T A ≤ field T {q}ᶜ := field_mono T (by
    intro r hr hq'
    exact hq ((show r = q from hq') ▸ hr))
  exact (condExp_condExp_of_le hl (field_le T _)).symm.trans
    ((condExp_congr_ae he).trans (by rw [condExp_zero]))

theorem Centered.distinct (h : Centered μ T)
    {j : Fin (k+1) → ℚ} (hj : Function.Injective j) (c : Fin (k+1) → Bool) :
    μ[product T j c | field T ∅] =ᵐ[μ] 0 := by
  have he : product T j c = fun y => turn (c 0) (T.letter (j 0) y) *
      product T (fun r : Fin k => j r.succ) (fun r => c r.succ) y := by
    funext y
    simp only [product,monomial,Fin.prod_univ_succ]
  rw [he]
  exact h.with_product (Set.notMem_empty _) _ (fun r he => Fin.succ_ne_zero r (hj he)) _

end LimitLaw

end
end AffineElliott
end
