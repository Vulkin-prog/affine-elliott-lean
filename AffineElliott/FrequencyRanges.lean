module

public import AffineElliott.GridBudget

/-! # Low and high frequency estimates for all short-period tests -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k d P : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {t : Fin k → ℝ}
    {T X : ℝ} {I : Finset ℕ} {w : ℕ → ℂ}

theorem log_low (ha : Forms a b) (hX : 2*shiftRadius (beta a b) ≤ X)
    (hi : InScale X I) (ht : 2 ≤ T) (hc : slopeCost (beta a b) 0 ≤ T)
    (hx : T^(requiredPower k d) ≤ X) (hb : momentSize (beta a b) t X ≤ T^(switchPower k d))
    (hP : 0 < P) (hp : (P:ℝ) ≤ T) (hw : Weight P w) :
    ‖(∑ n ∈ I, w n * wave (logPhase a b t) n) -
      cycle P w * cellIntegral (logPhase a b t) I‖ ≤ 5 * (X/T) := by
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge (beta a b)]
  have hx₀ := zero_lt_one.trans_le h₀
  have hb₀ := momentSize_nonneg (beta a b) t hx₀.le
  have hc₀ := slopeCost_nonneg (beta a b) 0
  have hf : Differentiates I (logPhase a b t) (logSlope (beta a b) t 0) :=
    fun x h => logPhase_deriv ha t (translate_pos hX (h.bounds hi h₀).1)
  have he := periodic_approx hi hP hw hf (fun x h => slope_upper ha.2.2 hX (h.bounds hi h₀).1 t 0)
  rw [pow_one] at he
  have hl := he.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right (hi.card_le h₀)
    (by positivity))).trans (comparison_budget ht hp hc hb₀ hb hx))
  have ht' : 1 ≤ T := by linarith
  rw [← mul_div_assoc]
  exact hl.trans (div_le_div_of_nonneg_left (by positivity) (zero_lt_one.trans_le ht')
    (le_self_pow₀ ht' (by positivity : (2:ℕ)^d ≠ 0)))

theorem log_high_sum (ha : Forms a b) (hX : 2*shiftRadius (beta a b) ≤ X)
    (hi : InScale X I) (ht : 2 ≤ T) (hd : 0 < d)
    (hc : slopeMajorant (beta a b) d ≤ T) (hs : packingCost (beta a b) d < T)
    (hx : T^(requiredPower k d) ≤ X) (hb : T^(switchPower k d) ≤ momentSize (beta a b) t X)
    (hu : momentSize (beta a b) t X ≤ X^d)
    (hP : 0 < P) (hp : (P:ℝ) ≤ T) (hw : Weight P w) :
    ‖∑ n ∈ I, w n * wave (logPhase a b t) n‖ ≤ 12*k*(X/T) := by
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge (beta a b)]
  have hx₀ := zero_lt_one.trans_le h₀
  have ht₁ : 1 ≤ T := by linarith
  have ht₀ := zero_lt_one.trans_le ht₁
  have hb₀ := (by positivity : 0 < T^(switchPower k d)).trans_le hb
  have hc₀ := zero_lt_one.trans_le (slopeMajorant_ge (beta a b) d)
  obtain ⟨l,r,s,u⟩ := scale_hierarchy k d
  have hL := (pow_le_pow_right₀ ht₁ (((l.trans r).trans s).trans u)).trans hx
  have hh : T ≤ X := (le_self_pow₀ ht₁ (lossPower_pos k).ne').trans hL
  obtain ⟨H,W,hW,hPW,hH,hHW,he⟩ := grid_choice hd hx₀ ht hP hp hb hu
  have h := slope_packing ha.2.2 hX hi hb₀ ht₁ hL d hs
  apply le_trans _ (show (k:ℝ)*(9*X/T+(X/T+2)) ≤ 12*k*(X/T) by
    rw [mul_div_assoc]
    have e := (one_le_div ht₀).mpr hh
    linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg k)])
  apply sparse_sum hi (by positivity) (by positivity) h
    (fun n => by rw [norm_mul,wave_norm,mul_one]; exact hw.2 n)
  intro J _ hJ hg
  have hj := regular_log ha hX hJ t T d hg
  exact grid_cancellation hJ h₀ hw hP hPW hW hHW ht₁ hH hj
    (by unfold slopeFloor; positivity) (by positivity) (by positivity) (tuned_grid ht hp hc hx he)

theorem log_high (ha : Forms a b) (hX : 2*shiftRadius (beta a b) ≤ X)
    (hi : InScale X I) (ht : 2 ≤ T) (hd : 0 < d)
    (hc : slopeMajorant (beta a b) d ≤ T) (hs : packingCost (beta a b) d < T)
    (hc' : slopeMajorant (beta a b) 0 ≤ T) (hs' : packingCost (beta a b) 0 < T)
    (hx : T^(requiredPower k d) ≤ X) (hb : T^(switchPower k d) ≤ momentSize (beta a b) t X)
    (hu : momentSize (beta a b) t X ≤ X^d)
    (hP : 0 < P) (hp : (P:ℝ) ≤ T) (hw : Weight P w) :
    ‖(∑ n ∈ I, w n * wave (logPhase a b t) n) -
      cycle P w * cellIntegral (logPhase a b t) I‖ ≤ 19*k*(X/T) := by
  have ht₁ : 1 ≤ T := by linarith
  obtain ⟨l,r,s,u⟩ := scale_hierarchy k d
  have hg := integral_saving ha hX ht₁ hc' hs'
    ((pow_le_pow_right₀ ht₁ (((l.trans r).trans s).trans u)).trans hx)
    t ((pow_le_pow_right₀ ht₁ (r.trans s)).trans hb) hi
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact (add_le_add (log_high_sum ha hX hi ht hd hc hs hx hb hu hP hp hw)
    ((mul_le_of_le_one_left (norm_nonneg _) (cycle_norm hP hw.2)).trans hg)).trans_eq (by ring)

end
end AffineElliott
end
