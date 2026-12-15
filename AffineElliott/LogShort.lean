module

public import AffineElliott.FrequencyRanges

/-! # Short-period estimates uniform in the polynomial height box -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k d : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X A η : ℝ}

theorem select_exponent (k d : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ X : ℝ, 0 < X → ((X^η)^3)^(requiredPower k d) = X := by
  have hn : 0 < requiredPower k d := Nat.add_pos_right _ (by decide : 0 < 3)
  refine ⟨(3*(requiredPower k d:ℝ))⁻¹,by positivity,fun X hx => ?_⟩
  rw [← pow_mul,← rpow_mul_natCast hx.le,Nat.cast_mul]
  rw [show ((3:ℕ):ℝ) = 3 by norm_num,inv_mul_cancel₀ (by positivity),rpow_one]

theorem log_short (ha : Forms a b) : LogShort a b := by
  intro A hA
  obtain ⟨d,hd⟩ := exists_nat_gt (A+1)
  have hd₀ : 0 < d := Nat.cast_pos.mp (by linarith : (0:ℝ) < d)
  obtain ⟨η,hη,he⟩ := select_exponent k d
  have h := tendsto_rpow_atTop hη
  let v := beta a b
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (2*shiftRadius v),
    h.eventually_ge_atTop 2,h.eventually_ge_atTop (19*k+5),
    h.eventually_ge_atTop (slopeMajorant v d),h.eventually_gt_atTop (packingCost v d),
    h.eventually_ge_atTop (slopeMajorant v 0),h.eventually_gt_atTop (packingCost v 0),
    momentSize_eventually v A] with X hx hX h₂ hk hc hs hc' hs' hB
  intro t ht I hi P hP hp w hw
  let T := (X^η)^3
  have h₁ : 1 ≤ X^η := by linarith
  have hx' := zero_lt_one.trans_le hx
  have ht' : X^η ≤ T := le_self_pow₀ h₁ (by decide)
  have ht₂ := h₂.trans ht'
  have hT := (he X hx').le
  have hb : momentSize v t X ≤ X^d :=
    (hB t ht).trans ((rpow_le_rpow_of_exponent_le hx hd.le).trans_eq (rpow_natCast X d))
  have hlim : (19*k+5)*(X/T) ≤ X/(X^η)^2 := by
    apply (mul_le_mul_of_nonneg_right hk (by unfold T; positivity)).trans_eq
    unfold T
    field_simp
  refine le_trans ?_ hlim
  rcases le_total (momentSize v t X) (T^switchPower k d) with hl|hl
  · have hm : slopeCost v 0 ≤ T := by
      apply le_trans _ (hc'.trans ht')
      unfold slopeMajorant
      linarith [slopeCost_nonneg v 1]
    exact (log_low ha hX hi ht₂ hm hT hl hP (hp.trans ht') hw).trans
      (mul_le_mul_of_nonneg_right (by simp) (by unfold T; positivity))
  exact (log_high ha hX hi ht₂ hd₀ (hc.trans ht') (hs.trans_le ht') (hc'.trans ht')
    (hs'.trans_le ht') hT hl hb hP (hp.trans ht') hw).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by unfold T; positivity))

end
end AffineElliott
end
