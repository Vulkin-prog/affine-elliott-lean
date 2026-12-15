module

public import AffineElliott.PrimeCells
public import AffineElliott.PrimeEnds

/-! # A cubic error for arbitrary prime intervals, uniform in conductor and height -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
open Chowla.PrimeTwist (conductorLog two_le_conductorLog dyadic_error_le)

theorem inv_log_two : (log 2)⁻¹ ≤ 2 := by
  rw [inv_le_iff_one_le_mul₀ (log_pos (by norm_num : (1:ℝ)<2))]
  linarith [Real.log_two_gt_d9]

variable {q : ℕ} [NeZero q]

theorem prime_rounded (hGRH : DirichletLNonvanishingRightOfHalf)
    (χ : DirichletCharacter ℂ q) (t : ℝ) {D : ℝ} (hD : 2 ≤ D)
    {l r : ℕ} (hl : 2 ≤ l) (hlD : D ≤ (↑(l+1:ℕ):ℝ)) (hlr : l ≤ r) (hr : (r:ℝ) ≤ 2*D) :
    ‖(∑ n ∈ Icc (l+1) r with n.Prime, twist χ t n) -
      (if χ = 1 then (1:ℂ) else 0) * (∫ v in (l:ℝ)..(r:ℝ), primeDensity t v)‖ ≤
      144000 * √D * (conductorLog q t (2*D))^3 + 6 := by
  have hlog := log_pos (show 1<D by linarith)
  have hcon := two_le_conductorLog (N:=q) t (show 1 ≤ 2*D by linarith)
  have hcon' : 0 ≤ conductorLog q t (2*D) := by linarith
  rcases hlr.eq_or_lt with e|h
  · subst r
    simp only [Icc_eq_empty_of_lt (Nat.lt_succ_self _),filter_empty,sum_empty,
      intervalIntegral.integral_same,mul_zero,sub_zero,norm_zero]
    positivity
  let E := 9000 * √(2*D+1) * (conductorLog q t (2*D))^3 * log (2*D+6)
  have hE : 0 ≤ E := by
    have hlog' := log_nonneg (show 1 ≤ 2*D+6 by linarith)
    unfold E
    positivity
  have hp := norm_prime_discrepancy (twist χ t) t
    (if χ = 1 then (1:ℂ) else 0) (by split <;> simp) (E:=1+E) hl h
    (fun m hm hmr => sharp_prime_prefix hGRH χ t (by omega)
      ((show (m:ℝ) ≤ r by exact_mod_cast hmr).trans hr))
  refine hp.trans ?_
  have h₁ := div_le_div_of_nonneg_left (show 0 ≤ 2*(1+E) by positivity)
    hlog (log_le_log (by linarith) hlD)
  have h₂ := (log_inv_anti (show (1:ℝ)<2 by norm_num) hD).trans inv_log_two
  have h₃ := (log_inv_anti (show (1:ℝ)<2 by norm_num)
    (show (2:ℝ) ≤ l by exact_mod_cast hl)).trans inv_log_two
  refine (add_le_add h₁ h₃).trans ?_
  rw [mul_add,mul_one,add_div,div_eq_mul_inv 2]
  have he : 2*E / log D ≤ 144000 * √D * (conductorLog q t (2*D))^3 :=
    dyadic_error_le hD t q
  linarith

/-- Uniform prime interval estimate with the principal integral retained.
No polynomial restriction on either the modulus or the frequency is needed. -/
theorem prime_interval (hGRH : DirichletLNonvanishingRightOfHalf)
    (χ : DirichletCharacter ℂ q) (t : ℝ) {D a b : ℝ} (hD : 2 ≤ D)
    (ha : D ≤ a) (hab : a ≤ b) (hb : b ≤ 2*D) {S : Finset ℕ} (hS : IntervalPoints a b S) :
    ‖(∑ n ∈ S with n.Prime, twist χ t n) -
      (if χ = 1 then (1:ℂ) else 0) * (∫ v in a..b, primeDensity t v)‖ ≤
      144012 * √D * (conductorLog q t (2*D))^3 := by
  have h₁ := prime_end_change (twist χ t) (fun n hn => twist_norm χ t hn.pos)
    (by linarith) hab hS
  have h₂ := prime_rounded hGRH χ t hD
    (Nat.le_floor (show ((2:ℕ):ℝ) ≤ a by push_cast; linarith))
    (by simpa using (ha.trans (Nat.lt_floor_add_one a).le)) (Nat.floor_mono hab)
    ((Nat.floor_le (by linarith)).trans hb)
  let z : ℂ := if χ = 1 then 1 else 0
  have h₃ : ‖z * (∫ v in (⌊a⌋₊:ℝ)..(⌊b⌋₊:ℝ), primeDensity t v) -
      z * (∫ v in a..b, primeDensity t v)‖ ≤ 4 := by
    rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by unfold z; split <;> simp)).trans
      ((prime_end_integral t (hD.trans ha) hab).trans (by linarith [inv_log_two]))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add h₂ h₃))).trans ?_)
  have h₄ := two_le_conductorLog (N:=q) t (show 1 ≤ 2*D by linarith)
  have h₅ : 1 ≤ √D * (conductorLog q t (2*D))^3 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by linarith))
      (one_le_pow₀ (by linarith))
  linarith

end
end AffineElliott
end
