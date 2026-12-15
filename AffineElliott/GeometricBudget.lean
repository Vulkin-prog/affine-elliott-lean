module

public import AffineElliott.LiouvilleBand

/-! # Absorbing both prime-sum errors on short geometric bands -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {D b A X η : ℝ}

theorem lower_log_fraction {x : ℝ} (hx : 0 < x) : (x-1)/x ≤ log x := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at h
  rw [sub_div,div_self hx.ne',one_div]
  linarith

theorem loglog_band_lower (hD : 1 ≤ log D) (hd : 0 < D) (he : 0 < η) (he' : η ≤ 1) :
    η / (4 * log D) ≤ log (log ((1+η)*D)) - log (log D) := by
  have h₁ := zero_lt_one.trans_le hD
  have h₂ : 0 < log (1+η) := log_pos (by linarith)
  have hh : log (1+η) ≤ 1 := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h₃ : η/2 ≤ log (1+η) := by
    apply le_trans _ (lower_log_fraction (by positivity))
    rw [add_sub_cancel_left]
    gcongr
    linarith
  rw [log_mul (by positivity) hd.ne',← log_div (by positivity) h₁.ne']
  apply le_trans _ (lower_log_fraction (by positivity))
  rw [show ((log (1+η)+log D)/log D - 1) / ((log (1+η)+log D)/log D) =
    log (1+η)/(log (1+η)+log D) by field_simp; ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem prime_error_budget (he : 0 < η) (he' : η ≤ 1) (A : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℝ, (log X)^10 ≤ D → D ≤ X →
      2 * primeError A X D ≤ D * (η * (log (log ((1+η)*D)) - log (log D))) := by
  let K := 8 * (144012 * (2*A+7)^3)
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop (K/η^2),
    (tendsto_pow_atTop (by decide : 10 ≠ 0)).comp tendsto_log_atTop |>.eventually
      (tendsto_log_atTop.eventually_ge_atTop 1)]
    with X hl hK hh D hD hx
  have hl' := zero_lt_one.trans_le hl
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
  change 1 ≤ log ((log X)^10) at hh
  have hu : 1 ≤ log D := hh.trans (log_le_log (by positivity) hD)
  have h₁ : (log X)^5 ≤ √D := (le_sqrt (by positivity) hd.le).mpr (by convert hD using 1; ring)
  have h₂ : K * (log X)^4 ≤ η^2 * √D := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (sq_nonneg η))
    exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos he)).mp hK)
      (by positivity : 0 ≤ log X ^ 4)).trans_eq (by ring)
  have h₃ := log_le_log hd hx
  have hm := mul_le_mul_of_nonneg_left (loglog_band_lower hu hd he he') he.le
  apply le_trans _ (mul_le_mul_of_nonneg_left hm hd.le)
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by linarith : 0 < 4 * log D)]
  by_cases h : 0 ≤ primeError A X D
  · apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃
      (by norm_num : (0:ℝ) ≤ 4)) (mul_nonneg (by norm_num) h))
    unfold K at h₂
    unfold primeError
    have hb := mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg D)
    rw [mul_assoc (η^2),← sq,sq_sqrt hd.le] at hb
    linarith only [hb]
  exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans (by positivity)

end
end AffineElliott
end
