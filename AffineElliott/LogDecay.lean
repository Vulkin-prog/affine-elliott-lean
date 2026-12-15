module

public import AffineElliott.SlopePacking
public import AffineElliott.Nonstationary

/-! # Uniform decay of the real integral away from the joint resonance region -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {T X B C : ℝ} {I : Finset ℕ}

def integralPower (k : ℕ) := 2*lossPower k + 2

theorem lossPower_pos (k : ℕ) : 0 < lossPower k := Nat.succ_pos _

theorem first_integral_budget (hx : 0 < X) (ht : 1 ≤ T) (hc : C ≤ T)
    (hb : T^(integralPower k) ≤ B) :
    2 / slopeFloor X T B k 0 + 2*X * ((C*B/X^2) / (slopeFloor X T B k 0)^2) ≤
      4 * (X/T) := by
  have ht' := zero_lt_one.trans_le ht
  have hb' : 0 < B := (by positivity : 0 < T^(integralPower k)).trans_le hb
  have he : 2*T^(lossPower k)*T + 2*C*(T^(lossPower k))^2*T ≤ 4*B := by
    have h₁ : T^(lossPower k)*T ≤ B := by
      rw [← pow_succ]
      exact (pow_le_pow_right₀ ht (by unfold integralPower; omega)).trans hb
    have h₂ : C*(T^(lossPower k))^2*T ≤ B := by
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
        (sq_nonneg _)) ht'.le).trans
      rwa [← pow_mul,← pow_succ',← pow_succ,mul_comm (lossPower k) 2]
    linarith only [h₁,h₂]
  rw [slopeFloor,pow_one]
  field_simp
  linarith only [he]

/-- Decay at any admissible separation parameter T, without bounding the
individual frequencies. -/
theorem integral_saving (ha : Forms a b) (hX : 2*shiftRadius (beta a b) ≤ X)
    (ht : 1 ≤ T) (hc : slopeMajorant (beta a b) 0 ≤ T)
    (hp : packingCost (beta a b) 0 < T) (hs : T^(lossPower k) ≤ X)
    (t : Fin k → ℝ) (hb : T^(integralPower k) ≤ momentSize (beta a b) t X)
    (hi : InScale X I) :
    ‖cellIntegral (logPhase a b t) I‖ ≤ 7*k*(X/T) := by
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge (beta a b)]
  have hx := zero_lt_one.trans_le h₀
  have ht' := zero_lt_one.trans_le ht
  have hb' : 0 < momentSize (beta a b) t X :=
    (by positivity : 0 < T^(integralPower k)).trans_le hb
  have hh : T ≤ X := (le_self_pow₀ ht (lossPower_pos k).ne').trans hs
  have he := slope_packing ha.2.2 hX hi hb' ht hs 0 hp
  apply le_trans _ (show (k:ℝ)*(4*(X/T)+(X/T+2)) ≤ 7*k*(X/T) by
    have e := (one_le_div ht').mpr hh
    linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg k)])
  apply sparse_sum hi (by positivity) (by positivity) he (cell_bound _)
  intro J _ hJ hg
  have h := regular_log ha hX hJ t T 0 hg
  have hl : 0 < slopeFloor X T (momentSize (beta a b) t X) k 0 := by
    unfold slopeFloor; positivity
  have hc' := zero_lt_one.trans_le (slopeMajorant_ge (beta a b) 0)
  exact (h.integral hJ hl).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (hJ.card_le h₀) (by positivity))).trans (first_integral_budget hx ht hc hb))

theorem log_decay (ha : Forms a b) : LogDecay a b := by
  intro δ hδ
  obtain ⟨T,ht,hc,hp,he⟩ : ∃ T : ℝ, 1 ≤ T ∧ slopeMajorant (beta a b) 0 ≤ T ∧
      packingCost (beta a b) 0 < T ∧ 7*k/δ < T := by
    have h : ∀ᶠ T : ℝ in atTop, 1 ≤ T ∧ slopeMajorant (beta a b) 0 ≤ T ∧
        packingCost (beta a b) 0 < T ∧ 7*k/δ < T :=
      (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
        ((eventually_gt_atTop _).and (eventually_gt_atTop _)))
    exact h.exists
  have ht' := zero_lt_one.trans_le ht
  refine ⟨_,one_le_pow₀ (n:=integralPower k) ht,?_⟩
  filter_upwards [eventually_ge_atTop (2*shiftRadius (beta a b)),
    eventually_ge_atTop (T^lossPower k),eventually_gt_atTop 0] with X hx hs he' t I hi hl
  apply resonance_size he'
  by_contra! hb
  have h := hl.trans (integral_saving ha hx ht hc hp hs t hb.le hi)
  rw [← mul_div_assoc,div_eq_mul_inv,mul_right_comm] at h
  have hu : 7*k < T*δ := (div_lt_iff₀ hδ).mp he
  have hg := le_of_mul_le_mul_right h he'
  rw [← div_eq_mul_inv,le_div_iff₀ ht'] at hg
  linarith

end
end AffineElliott
end
