module

public import AffineElliott.PrimeSums

/-! # Reciprocal weights for the continuous term in prime sums -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open intervalIntegral MeasureTheory Chowla.PrimeTwist
namespace Bias

def velocity (t x : ℝ) : ℂ := powerPhase t x / x

variable {t x a b : ℝ}

theorem velocity_eq (t : ℝ) (hx : 0 < x) :
    velocity t x = (x:ℂ)^((t:ℂ)*Complex.I-1) := by
  rw [velocity,powerPhase,Complex.cpow_sub _ _ (by exact_mod_cast hx.ne'), Complex.cpow_one]

theorem velocity_integrable (t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (velocity t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  have h : ∀ v ∈ Set.uIcc a b, 0 < v := fun _ hv => (lt_min ha hb).trans_le hv.1
  apply ContinuousOn.div
  · intro v hv
    exact (Complex.continuousAt_ofReal_cpow_const v _ (Or.inr (h v hv).ne')).continuousWithinAt
  · exact Complex.continuous_ofReal.continuousOn
  · intro v hv
    exact Complex.ofReal_ne_zero.mpr (h v hv).ne'

theorem velocity_bound (ht : t ≠ 0) (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ v in a..b, velocity t v‖ ≤ 2/|t| := by
  have hb := ha.trans_le hab
  have he : (t:ℂ)*Complex.I-1 ≠ -1 := by
    intro h
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero)
      (by linear_combination h)
  have h₀ : (0:ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    exact fun h => ha.not_ge h.1
  rw [intervalIntegral.integral_congr
    (show Set.EqOn (velocity t) (fun x : ℝ => (x:ℂ)^((t:ℂ)*Complex.I-1)) (Set.uIcc a b)
      from fun x hx => velocity_eq t ((lt_min ha hb).trans_le hx.1)),
    integral_cpow (Or.inr ⟨he,h₀⟩),sub_add_cancel,norm_div,norm_mul,
    Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
  change ‖powerPhase t b‖ + ‖powerPhase t a‖ ≤ 2
  rw [powerPhase_norm t hb,powerPhase_norm t ha]
  norm_num

theorem velocity_cell (t : ℝ) (hx : 0 < x) :
    ‖(((x+1)⁻¹:ℝ):ℂ) * (∫ v in x..x+1, powerPhase t v) -
      ∫ v in x..x+1, velocity t v‖ ≤ x⁻¹ - (x+1)⁻¹ := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    ((powerPhase_integrable t x (x+1)).const_mul _)
    (velocity_integrable t hx (by linarith))]
  have hc : ∀ v ∈ Set.uIoc x (x+1),
      ‖(((x+1)⁻¹:ℝ):ℂ) * powerPhase t v - velocity t v‖ ≤ x⁻¹ - (x+1)⁻¹ := by
    rw [Set.uIoc_of_le (by linarith)]
    intro v hv
    have h := hx.trans hv.1
    rw [velocity,div_eq_mul_inv,mul_comm (powerPhase t v),← Complex.ofReal_inv,
      ← sub_mul,← Complex.ofReal_sub,norm_mul,powerPhase_norm t h,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr
        (inv_anti₀ h hv.2))]
    rw [neg_sub]
    exact sub_le_sub (inv_anti₀ hx hv.1.le) le_rfl
  simpa using norm_integral_le_of_norm_le_const hc


theorem reciprocal_cells (t : ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ‖(∑ n ∈ Icc (a+1) b, (((n:ℝ)⁻¹:ℝ):ℂ) * poleCell t n) -
      ∫ v in (a:ℝ)..(b:ℝ), velocity t v‖ ≤ (a:ℝ)⁻¹ - (b:ℝ)⁻¹ := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n han ih =>
    have hn : 0 < (n:ℝ) := ha'.trans_le (by exact_mod_cast han)
    rw [sum_Icc_succ_top (by omega),poleCell_succ,Nat.cast_succ,
      ← intervalIntegral.integral_add_adjacent_intervals (velocity_integrable t ha' hn)
        (velocity_integrable t hn (by linarith)), add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add ih (velocity_cell t hn)).trans (by linarith))

def weightedCell (t : ℝ) (n : ℕ) :=
  (((log n)⁻¹:ℝ):ℂ) * ((((n:ℝ)⁻¹:ℝ):ℂ) * poleCell t n)

theorem pole_bound {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b)
    {ρ : ℝ} (hρ : 0 < ρ) (ht : ρ ≤ |t|) :
    ‖∑ n ∈ Icc (a+1) b, weightedCell t n‖ ≤ 2*(1 + 2/ρ) := by
  have hp (n : ℕ) (hn : a ≤ n) : 1 < (n:ℝ) := by
    exact_mod_cast (show 1 < n by omega)
  have hc : 0 < (a:ℝ) := by have := hp a le_rfl; linarith
  rcases hab.eq_or_lt with rfl|hl
  · simp only [Icc_eq_empty_of_lt (Nat.lt_succ_self _),sum_empty,norm_zero]; positivity
  have ht₀ := abs_pos.mp (hρ.trans_le ht)
  have hw := norm_sum_Icc_antitone (fun n => (((n:ℝ)⁻¹:ℝ):ℂ) * poleCell t n)
    (fun n => (log n)⁻¹) (B:=1+2/ρ) (show a+1 ≤ b from hl)
    (inv_nonneg.mpr (log_pos (hp b hab)).le)
    (fun n hn _ => log_inv_anti (hp n (by omega)) (by exact_mod_cast Nat.le_succ _))
    (by
      intro n hn _
      have hi := velocity_bound ht₀ hc (show (a:ℝ) ≤ n by exact_mod_cast (show a ≤ n by omega))
      have he := reciprocal_cells t (a:=a) (b:=n) (by omega) (by omega)
      have h₁ := inv_anti₀ (show (0:ℝ) < 1 by norm_num) (hp a le_rfl).le
      rw [inv_one] at h₁
      exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hi).trans
        (add_le_add ((sub_le_self _ (by positivity)).trans h₁)
          (div_le_div_of_nonneg_left (by norm_num) hρ ht))))
  refine hw.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (log_inv_anti (by norm_num : (1:ℝ)<2)
    (by exact_mod_cast (show 2 ≤ a+1 by omega))).trans inv_log_two

end Bias

end
end AffineElliott
end
