module

public import AffineElliott.SingleInverse
public import AffineElliott.Separation
public import AffineElliott.TruncatedPhase

/-! # An inverse estimate with the twisting height controlled by the smooth cutoff alone -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {y U δ : ℝ} {v : ℕ} {f w : ℕ → ℂ}

theorem smooth_height (hv : 0 < v) (hy : 1 ≤ y) (hl : 1 ≤ log y) (hu : 0 < U)
    (hf : CompleteDisk f) (hw : CompleteDisk w)
    (h : (v:ℝ)/U^2 < ‖∑ n ∈ smallParts y v, f n*w n‖) :
    log v < 6*U^2 * log y := by
  by_contra! he
  have h₁ := long_tail (T:={1}) hv hy hl (by positivity : 0 < 6*U^2) (by
    intro d hd
    obtain rfl := mem_singleton.mp hd
    exact ⟨mem_large.mpr ⟨⟨one_pos,hv⟩,smooth_one y⟩,by simpa⟩)
  rw [sum_singleton,Nat.div_one] at h₁
  apply h.not_ge
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ 1 ?_).trans
  · rw [nsmul_eq_mul,mul_one]
    exact h₁.trans_eq (by field_simp)
  intro n hn
  have h₀ := (mem_small.mp hn).1.1
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hw.2.1 n h₀)).trans (hf.2.1 n h₀)

/-- Only the cutoff y must be large. There is no upper bound on N.
The factor (log N)^8 in the original inverse estimate can be replaced
by (6 U² log y)^8. -/
theorem cutoff_inverse : ∀ᶠ U : ℝ in atTop, ∀ (y : ℝ) (N : ℕ), 1 ≤ y → U^8 ≤ log y →
    0 < N → log y / U ≤ log N → ∀ f B : ℕ → ℂ, CompleteDisk f →
    (∀ n, 0 < n → ‖B n‖ ≤ 1) → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℝ),
    264 / U * N < ‖∑ n ∈ Ioc 0 N, marked y f B n * twist χ s n‖ →
    ∃ t : ℝ, |t| ≤ (6*U^2*log y)^8 ∧
      distSq f (twist (χ.ringHomComp (starRingEnd ℂ)) (t-s)) y ≤ 7*log U := by
  obtain ⟨C,_,hc⟩ := truncate_cost
  filter_upwards [large_smooth_inverse,eventually_ge_atTop 2,tendsto_log_atTop.eventually_ge_atTop C]
    with U he hu hC
  intro y N hy hs hN hL f B hf hB q χ s h
  obtain ⟨h₁,h₂⟩ := inverse_window hu hs
  obtain ⟨v,hv,_,hv₁,hv₂⟩ := central_smooth hN hy hu (by linarith) hL
    hf.2.1 hB (twist_disk χ s) h
  have hh := smooth_height hv hy (by linarith) (by linarith) hf (twist_disk χ s) hv₂
  have hg : (v:ℝ)/U^2 < ‖∑ n ∈ Ioc 0 v, truncateAt y f n * twist χ s n‖ := by
    rw [sum_truncate]
    exact hv₂
  obtain ⟨t,ht,hd⟩ := he v (h₂.trans hv₁) _ ((complete_truncate y hf).mul (twist_disk χ s)) hg
  exact ⟨t,ht.trans (pow_le_pow_left₀ (log_nonneg (by exact_mod_cast hv)) hh.le _),
    (hc U y hu hy h₁ v hv₁ f hf q χ s t).trans (by linarith)⟩

theorem cutoff_polylog (U : ℝ) : ∀ᶠ y : ℝ in atTop, (6*U^2*log y)^8 ≤ y := by
  have h := (isLittleO_log_rpow_rpow_atTop 8 (by norm_num : (0:ℝ)<1)).def
    (by positivity : 0 < 1/((6*U^2)^8+1))
  filter_upwards [h,eventually_ge_atTop 0,tendsto_log_atTop.eventually_ge_atTop 0] with y he hy hl
  change ‖log y ^ (8:ℝ)‖ ≤ 1/((6*U^2)^8+1) * ‖y^(1:ℝ)‖ at he
  rw [rpow_one,norm_of_nonneg hy,show (8:ℝ) = ↑(8:ℕ) by norm_num,rpow_natCast,
    norm_of_nonneg (by positivity),one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at he
  rw [mul_pow]
  linarith [show 0 ≤ log y ^ 8 by positivity]

end
end AffineElliott
end
