module

public import AffineElliott.SingleInverse
public import AffineElliott.PrimitiveFit

/-! # Growing thresholds in the uniform twisted-mean test -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {α c A : ℝ}

theorem loglog_power (n : ℕ) (hα : 0 < α) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ X : ℝ in atTop, B*(log (log X))^n ≤ (log X)^α := by
  have h := (isLittleO_log_rpow_rpow_atTop (n:ℝ) hα).def (inv_pos.mpr hB)
  filter_upwards [tendsto_log_atTop.eventually h,tendsto_log_atTop.eventually_gt_atTop 0]
    with X he h
  change ‖log (log X) ^ (n : ℝ)‖ ≤ B⁻¹*‖(log X)^α‖ at he
  rw [rpow_natCast,norm_of_nonneg (rpow_nonneg h.le _),← div_eq_inv_mul] at he
  exact (mul_comm _ _).le.trans ((le_div_iff₀ hB).mp ((Real.le_norm_self _).trans he))

/-- Normalizing a real endpoint by its integer floor costs at most one
additional unit on the logarithmic scale. -/
theorem log_floor_lower {u : ℝ} (hu : 1 ≤ u) :
    0 < ⌊u⌋₊ ∧ log u - 1 ≤ log ⌊u⌋₊ := by
  have e : 0 < ⌊u⌋₊ := Nat.floor_pos.mpr hu
  have g : (1:ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast e
  have h := log_le_log (zero_lt_one.trans_le hu) (show u ≤ 2*⌊u⌋₊ by linarith [Nat.lt_floor_add_one u])
  rw [log_mul (by norm_num) (by positivity)] at h
  exact ⟨e,by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]⟩

theorem wide_endpoints (hA : 1 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, 0 < u → |log u-log X| ≤ A*(log (log X))^2 →
      0 < ⌊u⌋₊ ∧ log X/2 ≤ log ⌊u⌋₊ ∧ log ⌊u⌋₊ ≤ 2*log X := by
  filter_upwards [loglog_power 2 (show (0:ℝ)<1 by norm_num) (4*A) (by linarith),
    tendsto_log_atTop.eventually_ge_atTop 4] with X h hx
  rw [rpow_one] at h
  intro u hu hux
  rw [abs_le] at hux
  have hg := (log_nonneg_iff hu).mp (by linarith)
  have he := log_floor_lower hg
  exact ⟨he.1,by linarith [he.2],(log_le_log (Nat.cast_pos.mpr he.1)
    (Nat.floor_le hu.le)).trans (by linarith)⟩

theorem endpoint_growth :
    ∀ᶠ X : ℝ in atTop, (2*log X)^8 ≤ X := by
  have h := (isLittleO_log_rpow_rpow_atTop 8 (by norm_num : (0:ℝ) < 1)).def
    (show (0:ℝ) < (2^8)⁻¹ by positivity)
  filter_upwards [h,eventually_gt_atTop 1] with X hh hx
  change ‖log X ^ (8:ℝ)‖ ≤ (2^8:ℝ)⁻¹ * ‖X ^ (1:ℝ)‖ at hh
  rw [rpow_one,norm_of_nonneg (zero_le_one.trans hx.le),← div_eq_inv_mul,
    show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,rpow_natCast] at hh
  rw [mul_pow,mul_comm]
  exact (le_div_iff₀ (by positivity : (0:ℝ)<2^8)).mp ((Real.le_norm_self _).trans hh)

/-- A failure of the test yields a fit to the conjugate of its own character.
No primitivity is needed, and the height correction is explicit. -/
theorem twist_witness (hA : 1 ≤ A) (hc : 0 < c) (hα : 8*c ≤ α) :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, exp ((log X)^α) ≤ y → y ≤ X →
    ∀ f B : ℕ → ℂ, CompleteDisk f → (∀ n, 0 < n → ‖B n‖ ≤ 1) →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s u : ℝ),
    0 < u → |log u-log X| ≤ A*(log (log X))^2 →
    264*u/(log X)^c < ‖∑ n ∈ Ioc 0 ⌊u⌋₊, marked y f B n * twist χ s n‖ →
    ∃ t : ℝ, |t| ≤ (2*log X)^8 ∧
      distSq f (twist (χ.ringHomComp (starRingEnd ℂ)) (t-s)) y ≤ 7*c*log (log X) := by
  filter_upwards [wide_endpoints hA,(log_power_grows hc).eventually single_inverse,
    (log_power_grows hc).eventually_ge_atTop 2,tendsto_log_atTop.eventually_ge_atTop 1]
    with X he hi hU hL
  intro y hy hyX f B hf hB q χ s u hu hus hl
  obtain ⟨hN,hℓ,hr⟩ := he u hu hus
  have hxp := zero_lt_one.trans_le hL
  have hy₁ : 1 ≤ y := (one_le_exp_iff.mpr (rpow_nonneg hxp.le _)).trans hy
  have hh : ((log X)^c)^8 ≤ log y := by
    have hw := log_le_log (exp_pos _) hy
    rw [log_exp] at hw
    rw [← rpow_mul_natCast hxp.le]
    exact (rpow_le_rpow_of_exponent_le hL (by norm_num; linarith)).trans hw
  have hg : log y / (log X)^c ≤ log ⌊u⌋₊ :=
    (div_le_div₀ hxp.le (log_le_log (zero_lt_one.trans_le hy₁) hyX) (by norm_num : (0:ℝ)<2) hU).trans hℓ
  have ht : 264/(log X)^c * ⌊u⌋₊ < ‖∑ n ∈ Ioc 0 ⌊u⌋₊, marked y f B n * twist χ s n‖ := by
    rw [div_mul_eq_mul_div]
    exact lt_of_le_of_lt (by gcongr; exact Nat.floor_le hu.le) hl
  obtain ⟨t,ht',hd⟩ := hi y _ hy₁ hh hN hg f B hf hB q χ s ht
  rw [log_rpow hxp] at hd
  exact ⟨t,ht'.trans (pow_le_pow_left₀ (log_nonneg (by exact_mod_cast hN)) hr 8),by linarith⟩

theorem missing_estimate (hA : 1 ≤ A) (hc : 0 < c) (hα : 8*c ≤ α) :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, exp ((log X)^α) ≤ y → y ≤ X →
    ∀ f B : ℕ → ℂ, CompleteDisk f → (∀ n, 0 < n → ‖B n‖ ≤ 1) →
    ¬HasFit f X y (A+A) (9*c) →
    ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ (log X)^A → ∀ χ : DirichletCharacter ℂ q,
    ∀ s : ℝ, |s| ≤ X^A → ∀ u : ℝ, 0 < u → |log u-log X| ≤ A*(log (log X))^2 →
    ‖∑ n ∈ Ioc 0 ⌊u⌋₊, marked y f B n * twist χ s n‖ ≤ 264*u/(log X)^c := by
  filter_upwards [twist_witness hA hc hα,low_cost (show 0 < A+A by linarith) hc,
    endpoint_growth,eventually_ge_atTop 2,tendsto_log_atTop.eventually_ge_atTop 1]
    with X hw hh he hx hl
  intro y hy hyX f B hf hB hm q hq hq' χ s hs u hu hus
  by_contra! h
  obtain ⟨t,ht,hd⟩ := hw y hy hyX f B hf hB q χ s u hu hus h
  have ht' : |t| ≤ X^A := (ht.trans he).trans (self_le_rpow_of_one_le (by linarith) hA)
  exact hm (primitive_fit hf (χ.ringHomComp (starRingEnd ℂ))
    (hq'.trans (rpow_le_rpow_of_exponent_le hl (by linarith : A ≤ A+A)))
    (difference_box hx hA ht' hs) (by linarith))

end
end AffineElliott
end
