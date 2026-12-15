module

public import AffineElliott.VaryBand

/-! # Second replacement with a free factor satisfying only the fixed-prime rule -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Paired

theorem compare_box {x y A : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hl : 2 ≤ log y)
    (hxy : x ≤ y^2) (hA : 1 ≤ A) :
    splitScale x (1/2) ≤ splitScale y 1 ∧
    ∀ c : Candidate, c.inBox x A → c.inBox y (2*A) := by
  have hlog := log_le_log (zero_lt_one.trans_le hx) hxy
  rw [log_pow] at hlog
  norm_num at hlog
  have he : log x ≤ (log y)^2 := by nlinarith
  have h₀ := log_nonneg hy
  constructor
  · apply exp_le_exp.mpr
    refine (rpow_le_rpow (log_nonneg hx) he (by norm_num : 0 ≤ (1/2:ℝ)/3)).trans_eq ?_
    rw [← rpow_natCast_mul h₀]
    norm_num
  intro c hc
  have hA' := zero_le_one.trans hA
  constructor
  · refine hc.1.trans ((rpow_le_rpow (log_nonneg hx) he hA').trans_eq ?_)
    rw [← rpow_natCast_mul h₀]
    norm_num
  refine hc.2.trans ((rpow_le_rpow (zero_le_one.trans hx) hxy hA').trans_eq ?_)
  rw [← rpow_natCast_mul (zero_le_one.trans hy)]
  norm_num

end Paired

namespace Paired
variable {k p q M d : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ}
    {X : ℕ → ℝ} {D w : ℕ → ℕ → ℂ} {F G : ℕ → Fin k → ℕ → ℂ}
    {ε δ : ℝ}
variable {c : ℕ → Fin k → Candidate} {z : ℕ → Fin k → ℝ} {W : ℕ → ℕ} {A : ℝ}

theorem rescaled_switch (hM : 0 < M) (hA : 1 ≤ A) (hp : 0 < p) (hq : 0 < q)
    (hX : Tendsto X atTop atTop) (hW : Tendsto W atTop atTop)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).inBox (X i) A)
    (hz : ∀ᶠ i in atTop, W i ≤ splitScale (X i) (1/2) ∧
      ∀ j, (c i j).q ≤ W i ∧ (W i:ℝ) ≤ z i j ∧ z i j ≤ splitScale (X i) (1/2))
    (s : ℕ → Fin k → GeneralSite) :
    SwitchRule (fun i => Katai.pairScale p q * X i) M
      (fun i j => siteKernel (s i j) (c i j) (z i j))
      (fun i j => reducedKernel (s i j) (c i j) (W i) (z i j)) := by
  have hY := hX.const_mul_atTop (Katai.pairScale_pos hp q)
  have hb : ∀ᶠ i in atTop, splitScale (X i) (1/2) ≤ splitScale (Katai.pairScale p q * X i) 1 ∧
      ∀ j, (c i j).inBox (Katai.pairScale p q * X i) (2*A) := by
    filter_upwards [hX.eventually (scales hp hq),hc,(tendsto_log_atTop.comp hY).eventually_ge_atTop 2]
      with i h hi hl
    have he := compare_box (h.1.le.trans h.2.2.1) h.1.le hl h.2.2.2 hA
    exact ⟨he.1,fun j => he.2 _ (hi j)⟩
  refine variable_switch hM (by linarith : 1 ≤ 2*A) hY hW (hb.mono fun _ h => h.2) ?_ s
  filter_upwards [hz,hb] with i hi h
  exact ⟨hi.1.trans h.1,fun j => ⟨(hi.2 j).1,(hi.2 j).2.1,(hi.2 j).2.2.trans h.1⟩⟩

/-- No lower bound on the accuracy of any candidate is required for
this comparison. The free factor may depend on the sample. -/
theorem free_band (ha : Forms a b) (hM : 0 < M) (hA : 1 ≤ A)
    (hX : Tendsto X atTop atTop) (hW : Tendsto W atTop atTop) (hw : ∀ i, Weight M (w i))
    (hb : ∀ᶠ i in atTop, ∀ n, 0 < n → ‖D i n‖ ≤ 1)
    (hr : ∀ p : ℕ, p.Prime → ∀ᶠ i in atTop, PrimeRule (D i) p)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).inBox (X i) A)
    (hz : ∀ᶠ i in atTop, W i ≤ splitScale (X i) (1/2) ∧
      ∀ j, (c i j).q ≤ W i ∧ (W i:ℝ) ≤ z i j ∧ z i j ≤ splitScale (X i) (1/2))
    (s : ℕ → Fin k → GeneralSite) (d : ℕ) :
    CubeSmall X d (fun i n => D i (lin (a 0) (b 0) n) *
      (tailRow a b (fun j => siteKernel (s i j) (c i j) (z i j)) (w i) n -
       tailRow a b (fun j => reducedKernel (s i j) (c i j) (W i) (z i j)) (w i) n)) :=
  transfer ha hX hw hb hr (Eventually.of_forall fun _ _ => siteKernel_bound _ _ _)
    (Eventually.of_forall fun _ _ => reducedKernel_bound _ _ _ _)
    (fun _ _ hp hq => rescaled_switch hM hA hp hq hX hW hc hz s) d

end Paired

end
end AffineElliott
end
