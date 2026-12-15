module

public import AffineElliott.GridChoice

/-! # Simultaneous savings for every product of grid shifts -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {X B C T : ℝ} {P W H k d : ℕ}

theorem scale_hierarchy (k d : ℕ) :
    lossPower k ≤ integralPower k ∧ integralPower k ≤ minPower k d ∧
    minPower k d ≤ switchPower k d ∧ switchPower k d ≤ requiredPower k d := by
  have : 1 ≤ 2^d := Nat.one_le_pow d 2 (by omega)
  unfold requiredPower switchPower minPower integralPower
  omega

theorem comparison_budget (ht : 2 ≤ T) (hp : (P:ℝ) ≤ T)
    (hc : C ≤ T) (hb : 0 ≤ B) (hu : B ≤ T^(switchPower k d))
    (hx : T^(requiredPower k d) ≤ X) :
    4*P + 2*X*((2*P+1)*(C*B/X)) ≤ 5*X/T^(2^d) := by
  have ht₁ : 1 ≤ T := by linarith
  have ht₀ := zero_lt_one.trans_le ht₁
  have hx₀ := (by positivity : 0 < T^(requiredPower k d)).trans_le hx
  let Z := T^(switchPower k d)
  have hz : 1 ≤ Z := one_le_pow₀ ht₁
  have hz₀ := zero_lt_one.trans_le hz
  have he : 2*(P:ℝ)+1 ≤ 3*T := by linarith
  have h : 4*P + 2*X*((2*P+1)*(C*B/X)) ≤ 10*T^2*Z := by
    have h₁ : (P:ℝ) ≤ T^2*Z := hp.trans ((le_self_pow₀ ht₁ (by decide : 2 ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) hz))
    have h₂ : 2*X*((2*P+1)*(C*B/X)) ≤ 6*T^2*Z := by
      calc
        _ ≤ 2*X*((3*T)*(T*Z/X)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul hc hu hb ht₀.le) hx₀.le) (by positivity)).trans
          exact mul_le_mul_of_nonneg_right he (by positivity)
        _ = _ := by field_simp; ring
    linarith
  refine h.trans ?_
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 5))
  rw [requiredPower,pow_add,pow_add]
  change 10*T^2*Z*T^(2^d) ≤ 5*(Z*T^(2^d)*T^3)
  have hr := mul_le_mul_of_nonneg_right ht (show 0 ≤ 5*Z*T^(2^d)*T^2 by positivity)
  linarith only [hr]

theorem difference_integral_budget (hx : 0 < X) (ht : 1 ≤ T) (hc : C ≤ T)
    (hb : T^(minPower k d) ≤ B) :
    2 / (B/(X*T^(lossPower k))) + 2*X * ((C*B/X^2) / (B/(X*T^(lossPower k)))^2) ≤
      4*X/T^(2^d) := by
  have ht' := zero_lt_one.trans_le ht
  have hb' : 0 < B := (by positivity : 0 < T^(minPower k d)).trans_le hb
  have h₁ : T^(lossPower k)*T^(2^d) ≤ B := by
    rw [← pow_add]
    exact (pow_le_pow_right₀ ht (by unfold minPower; omega)).trans hb
  have h₂ : C*(T^(lossPower k))^2*T^(2^d) ≤ B := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
      (sq_nonneg _)) (by positivity)).trans
    rw [← pow_mul,← pow_succ',← pow_add]
    exact (pow_le_pow_right₀ ht (by unfold minPower; omega)).trans hb
  field_simp
  linarith only [h₁,h₂]

theorem tuned_grid (ht : 2 ≤ T) (hp : (P:ℝ) ≤ T)
    (hc : C ≤ T) (hx : T^(requiredPower k d) ≤ X)
    (h : ∀ r : ℝ, (W:ℝ)^d ≤ r → r ≤ ((H:ℝ)*W)^d →
        T^(minPower k d) ≤ B*r/X^d ∧ B*r/X^d ≤ T^(switchPower k d)) :
    GridBound X T (slopeFloor X T B k d) (C*B/X^(d+1)) (C*B/X^(d+2)) P W H d := by
  have ht₁ : 1 ≤ T := by linarith
  have ht₀ := zero_lt_one.trans_le ht₁
  have hx₀ := (by positivity : 0 < T^(requiredPower k d)).trans_le hx
  intro r hl hu
  obtain ⟨h₁,h₂⟩ := h r hl hu
  have he := comparison_budget ht hp hc ((by positivity : 0 ≤ T^(minPower k d)).trans h₁) h₂ hx
  have hh := difference_integral_budget hx₀ ht₁ hc h₁
  rw [show C*B/X^(d+1)*r = C*(B*r/X^d)/X by rw [pow_succ]; ring,
    show C*B/X^(d+2)*r = C*(B*r/X^d)/X^2 by rw [pow_add]; ring,
    show slopeFloor X T B k d * r = B*r/X^d/(X*T^(lossPower k)) by rw [slopeFloor,pow_succ]; ring]
  exact (add_le_add he hh).trans_eq (by ring)

end
end AffineElliott
end
