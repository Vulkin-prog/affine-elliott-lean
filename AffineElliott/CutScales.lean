module

public import AffineElliott.RankinProduct
public import AffineElliott.DriftScales

/-! # Uniform Rankin saving and subpolynomial periods -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k : ℕ} {α X A ε η : ℝ}

def divCutoff (X : ℝ) := ⌊exp ((log X)^(3/4:ℝ))⌋₊

def cutTilt (k : ℕ) (X : ℝ) := (4*k*(log X)^(1/2:ℝ))⁻¹

theorem divCutoff_small (hη : 0 < η) : ∀ᶠ X : ℝ in atTop, (divCutoff X:ℝ) ≤ X^η := by
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually_gt_atTop 0,
    (log_power_grows (show (0:ℝ) < 1/4 by norm_num)).eventually_ge_atTop η⁻¹] with X hx hl he
  apply (Nat.floor_le (exp_pos _).le).trans
  rw [← le_log_iff_exp_le (by positivity),log_rpow hx]
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ (log X)^(3/4:ℝ) by positivity)
  rw [← rpow_add hl,show (3/4:ℝ)+1/4 = 1 by norm_num,rpow_one,← div_eq_mul_inv,
      div_le_iff₀ hη,mul_comm] at h
  exact h

theorem polylog_small (A : ℝ) (hη : 0 < η) : ∀ᶠ X : ℝ in atTop, (log X)^A ≤ X^η := by
  have e := (isLittleO_log_rpow_rpow_atTop A hη).def zero_lt_one
  filter_upwards [e,eventually_gt_atTop 0] with X h hx
  simpa only [one_mul,norm_of_nonneg (rpow_nonneg hx.le η)] using (Real.le_norm_self _).trans h

theorem cutTilt_range (hk : 0 < k) (hα : α ≤ 1) (h : 1 ≤ log X) :
    0 ≤ cutTilt k X ∧ cutTilt k X*k*log (splitScale X α) ≤ 1/4 := by
  have hl := zero_lt_one.trans_le h
  refine ⟨by unfold cutTilt; positivity,?_⟩
  rw [cutTilt,splitScale,log_exp,inv_mul_eq_div,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  have he := rpow_le_rpow_of_exponent_le h (show α/3 ≤ (1/2:ℝ) by linarith)
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k)]

theorem cut_saving (hk : 0 < k) :
    ∀ᶠ X : ℝ in atTop, 0 < divCutoff X ∧
      (2*rankinConstant k+1) * log (log X) ≤ cutTilt k X * log (divCutoff X) := by
  have hc := rankinConstant_nonneg k
  filter_upwards [loglog_power 1 (show (0:ℝ) < 1/4 by norm_num)
      (8*k*(2*rankinConstant k+1)) (by positivity),
    (log_power_grows (show (0:ℝ)<3/4 by norm_num)).eventually_ge_atTop 2,
    tendsto_log_atTop.eventually_gt_atTop 0] with X he hv hl
  obtain ⟨hp,h⟩ := log_floor_lower (one_le_exp_iff.mpr (show 0 ≤ (log X)^(3/4:ℝ) by positivity))
  rw [log_exp] at h
  rw [pow_one] at he
  have hu := mul_le_mul_of_nonneg_right he (show 0 ≤ (log X)^(1/2:ℝ) by positivity)
  rw [← rpow_add hl,show (1/4:ℝ)+1/2 = 3/4 by norm_num] at hu
  refine ⟨hp,?_⟩
  rw [divCutoff,cutTilt,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  linarith only [hu,h,hv]

theorem cut_scales (a : Fin k → ℕ) (b : Fin k → ℤ) (hk : 0 < k) (hu : α ≤ 1)
    (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, 0 < divCutoff X ∧ 0 ≤ cutTilt k X ∧
      cutTilt k X * k * log (splitScale X α) ≤ 1/4 ∧
      cutCost a b (splitScale X α) (cutTilt k X) (divCutoff X) ≤ ε := by
  filter_upwards [cut_saving hk,mertens_twice,eventually_gt_atTop (0:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1,tendsto_log_atTop.eventually_ge_atTop
      (2*k*formSize a b / ε)] with X he hm hx hl hb
  obtain ⟨hr,ht⟩ := cutTilt_range hk hu hl
  obtain ⟨hD,he⟩ := he
  have hz : splitScale X α ≤ X := by
    rw [splitScale,← le_log_iff_exp_le hx]
    simpa using rpow_le_rpow_of_exponent_le hl (show α/3 ≤ 1 by linarith)
  let E := rankinConstant k * ∑ p ∈ primes (splitScale X α), 1/(p:ℝ)
  have hl' := zero_lt_one.trans_le hl
  have hp : log X * exp E ≤ (divCutoff X:ℝ) ^ cutTilt k X := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul hl'.ne' (exp_pos E).ne',
      log_exp,log_rpow (Nat.cast_pos.mpr hD)]
    unfold E
    linarith only [mul_le_mul_of_nonneg_left (hm _ hz) (rankinConstant_nonneg k),he]
  refine ⟨hD,hr,ht,?_⟩
  rw [cutCost,div_le_iff₀ (by positivity)]
  have h₀ := (div_le_iff₀ hε).mp hb
  exact (mul_le_mul_of_nonneg_right h₀ (exp_pos E).le).trans
    ((by apply le_of_eq; ring : log X * ε * exp E ≤ ε * (log X * exp E)).trans
      (mul_le_mul_of_nonneg_left hp hε.le))

end
end AffineElliott
end
