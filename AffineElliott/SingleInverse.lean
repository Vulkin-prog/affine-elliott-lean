module

public import AffineElliott.SmoothTest
public import AffineElliott.Central

/-! # A finite inverse criterion for arbitrary cofactor weights -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {U y : ℝ}

theorem log_ratio_small (hu : 0 < U) {x : ℝ} (hx : U^6 ≤ x) :
    log x / x ≤ 2/U^3 := by
  have h : 0 < x := (by positivity : 0 < U^6).trans_le hx
  have hp := sqrt_pos_of_pos h
  have hl : U^3 ≤ √x := (le_sqrt (by positivity) h.le).mpr (by linarith)
  have he : log x ≤ 2*√x := by
    have e := log_pow (√x) 2
    rw [sq_sqrt h.le,Nat.cast_ofNat] at e
    linarith [log_le_self hp.le]
  rw [div_le_div_iff₀ h (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ U^3 by positivity),
    mul_le_mul_of_nonneg_left hl hp.le,sq_sqrt h.le]

theorem cost_halasz {C x : ℝ} (hC : 0 < C) (hUC : 7*C ≤ U) (hu : 2 ≤ U)
    (hx : U^6 ≤ x) :
    C * ((4*log U + 1)*exp (-(4*log U)) + log x / x) ≤ 1/U^2 := by
  have hu₀ : 0 < U := by linarith
  have h : exp (-(4*log U)) = 1/U^4 := by
    rw [exp_neg,← show exp (log U)^4 = U^4 from by rw [exp_log hu₀],← exp_natCast_mul]
    norm_num
  have h₁ : (4*log U + 1)*exp (-(4*log U)) ≤ 5/U^3 := by
    rw [h]
    field_simp
    linarith [log_le_self hu₀.le]
  calc
    _ ≤ C * (5/U^3 + 2/U^3) := mul_le_mul_of_nonneg_left (add_le_add h₁ (log_ratio_small hu₀ hx)) hC.le
    _ ≤ _ := by rw [← add_div]; field_simp; linarith

/-- Inverse Halász at a flexible threshold. -/
theorem large_smooth_inverse : ∀ᶠ U : ℝ in atTop, ∀ v : ℕ, U^6 ≤ log v →
    ∀ a, CompleteDisk a → (v:ℝ)/U^2 < ‖∑ n ∈ Ioc 0 v, a n‖ →
    ∃ t : ℝ, |t| ≤ (log v)^8 ∧ distSq a (arch t) v < 4 * log U := by
  obtain ⟨C,v₀,hC,h⟩ := complete_halasz
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (7*C),
    (tendsto_pow_atTop (by decide : 6 ≠ 0)).eventually_ge_atTop v₀]
    with U hu hg ht
  intro v hv a ha hl
  have hf : v₀ ≤ v := (ht.trans hv).trans (log_le_self (Nat.cast_nonneg _))
  by_contra! hn
  have he := h v hf a ha (4*log U) (by have := log_nonneg (show 1 ≤ U by linarith); positivity) hn
  apply hl.not_ge
  exact he.trans (by
    convert mul_le_mul_of_nonneg_left (cost_halasz hC hg hu hv) (Nat.cast_nonneg (α:=ℝ) v) using 1 <;> ring)

theorem inverse_window (hu : 2 ≤ U) (hs : U^8 ≤ log y) :
    2*U ≤ log y ∧ U^6 ≤ log y / U - 1 := by
  have hU : 0 < U := by linarith
  have h₁ : 1 ≤ U := by linarith
  have h₂ : 1 ≤ U^6 := one_le_pow₀ h₁
  have he : U^6 + 1 ≤ U^7 := by rw [pow_succ]; nlinarith
  have hg : U^7 ≤ log y / U := (le_div_iff₀ hU).mpr (by simpa [pow_succ] using hs)
  constructor
  · exact (le_div_iff₀ hU).mp (show 2 ≤ log y / U by linarith)
  linarith

/-- A marked mean above 264/U produces a single candidate on the *full* smooth
prime range, at squared distance at most 7 log U. This holds for all sufficiently
large U independently of all the data, whether U is fixed or growing. -/
theorem single_inverse : ∀ᶠ U : ℝ in atTop, ∀ (y : ℝ) (N : ℕ), 1 ≤ y → U^8 ≤ log y →
    0 < N → log y / U ≤ log N → ∀ f B : ℕ → ℂ, CompleteDisk f →
    (∀ n, 0 < n → ‖B n‖ ≤ 1) → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℝ),
    264 / U * N < ‖∑ n ∈ Ioc 0 N, marked y f B n * twist χ s n‖ →
    ∃ t : ℝ, |t| ≤ (log N)^8 ∧
      distSq f (twist (χ.ringHomComp (starRingEnd ℂ)) (t-s)) y ≤ 7*log U := by
  obtain ⟨C,_,hc⟩ := truncate_cost
  filter_upwards [large_smooth_inverse,eventually_ge_atTop 2,tendsto_log_atTop.eventually_ge_atTop C]
    with U he hu hC
  intro y N hy hs hN hL f B hf hB q χ s h
  obtain ⟨h₁,h₂⟩ := inverse_window hu hs
  obtain ⟨v,hv,hvN,hv₁,hv₂⟩ := central_smooth hN hy hu (by linarith) hL
    hf.2.1 hB (twist_disk χ s) h
  have hg : (v:ℝ)/U^2 < ‖∑ n ∈ Ioc 0 v, truncateAt y f n * twist χ s n‖ := by
    rw [sum_truncate]
    exact hv₂
  obtain ⟨t,ht,hd⟩ := he v (h₂.trans hv₁) _ ((complete_truncate y hf).mul (twist_disk χ s)) hg
  refine ⟨t,ht.trans (pow_le_pow_left₀ (log_nonneg (by exact_mod_cast hv))
    (log_le_log (Nat.cast_pos.mpr hv) (Nat.cast_le.mpr hvN)) 8),?_⟩
  exact (hc U y hu hy h₁ v hv₁ f hf q χ s t).trans (by linarith)

end
end AffineElliott
end
