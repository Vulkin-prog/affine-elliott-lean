module

public import AffineElliott.NilInverse

/-! # Both conclusions of Theorem 10.1 on comparable dyadic intervals -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH Chowla
open Chowla.Direct (NativeWord NativeSource)
open Chowla.Wave (Source)
variable {j u h : ℕ} {q δ : ℝ} {X Y : ℕ → ℝ} {s : ℕ → Signal} {H : ℕ → ℕ}

theorem array_gowers (hGRH : DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X s) (hy : Comparable X Y)
    (hh : Tendsto H atTop atTop) (hle : ∀ᶠ i in atTop, (H i:ℝ) ≤ Y i)
    (hj : 1 ≤ j) :
    Tendsto (fun i => arrayAverage (s i) (j+1) (Y i) (H i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨q,hq,κ,hκ,h⟩ := average_estimate hj (by positivity : 0 < ε/4)
  have h₁ := (nil_orthogonality hGRH hs hy hh hle hj hq).div_const κ
  rw [zero_div] at h₁
  filter_upwards [h₁.eventually_lt_const (half_pos hε),(hy.large hs.1).eventually_ge_atTop 1,
    hh.eventually_gt_atTop 0] with i hi hY hH
  have h₀ : 0 ≤ arrayAverage (s i) (j+1) (Y i) (H i) :=
    div_nonneg (sum_nonneg fun _ _ => blockGowers_nonneg ..) (zero_le_one.trans hY)
  rw [dist_zero_right,Real.norm_of_nonneg h₀]
  apply (h _ _ hY _ hH).trans_lt
  linarith

/-- Y may vary relative to X, between any two fixed positive multiples.
The supremum ranges jointly over the subinterval and the nilsequence. -/
theorem local_array (hGRH : DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X s) (hy : Comparable X Y)
    (hh : Tendsto H atTop atTop) (hle : ∀ᶠ i in atTop, (H i:ℝ) ≤ Y i) :
    (∀ j : ℕ, 1 ≤ j → ∀ q : ℝ, 0 ≤ q →
      Tendsto (fun i => nilAverage (s i) j q (Y i) (H i)) atTop (𝓝 0)) ∧
    (∀ d : ℕ, 2 ≤ d → Tendsto (fun i => arrayAverage (s i) d (Y i) (H i)) atTop (𝓝 0)) := by
  refine ⟨fun _ hj _ hq => nil_orthogonality hGRH hs hy hh hle hj hq,?_⟩
  rintro (_|d) hd
  · omega
  exact array_gowers hGRH hs hy hh hle (by omega : 1 ≤ d)

end
end AffineElliott
end
