module

public import Chowla.Mellin.Cofactor
public import Chowla.Archimedean.Margins
public import Mathlib.Tactic.Linarith

/-! # The fixed logarithmic budget required by the Mellin reduction -/
set_option linter.concreteInstances false

@[expose] public noncomputable section
open Finset Filter Real
namespace Chowla.Mellin
open Ladder Terminal Chowla.PrimeTwist.Spectrum

/-- A sufficient budget for all the divisors, moduli and frequencies
attached to one family of windows. -/
structure Control [σ₀ : Signal] (X C B : ℝ) (j k A : ℕ) : Prop where
  tests : TestsAt A X
  base : 2 ≤ X
  rad : 1 ≤ R X
  logs : 4 ≤ log (R X)
  height : X^(C+3) ≤ X^A
  depth : k+1 ≤ A
  width : A*R X ≤ log X
  power : (rate X k)^14 ≤ (log X)^44
  room : ∀ Q : ℝ, 1 ≤ Q → log Q ≤ B * R X →
    ((j:ℝ)+2)*log (2*Q) + 8 ≤ A*R X

theorem eventual_control (C B : ℝ) (j k : ℕ) :
    ∀ᶠ d in arrays, ∃ A, @Control d.sig d.x C B j k A := by
  let A := max (k+1) (max ⌈C+3⌉₊ ⌈((j:ℝ)+2)*(B+1)+8⌉₊)
  have h₁ : C+3 ≤ (A:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (le_trans (le_max_left ..) (le_max_right ..)))
  have h₂ : ((j:ℝ)+2)*(B+1)+8 ≤ (A:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (le_trans (le_max_right ..) (le_max_right ..)))
  filter_upwards [tests_eventually A,base_large.eventually_ge_atTop 2,
      (R_tendsto.comp base_large).eventually_ge_atTop 1,
      (tendsto_log_R.comp base_large).eventually_ge_atTop 4,
      base_large.eventually (log_room A),
      base_large.eventually (rate_lt_exp k (by norm_num : (0:ℝ)<1))]
      with d ht hx hr hl he hp
  let _ : Signal := d.sig
  let X := d.x
  have hx : 2 ≤ X := by exact hx
  have hr : 1 ≤ R X := by exact hr
  have hl : 4 ≤ log (R X) := by exact hl
  have hx₁ : 1 < X := by linarith
  refine ⟨A,ht,hx,hr,hl,?_,le_max_left ..,he,?_,?_⟩
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx₁.le h₁
  · rw [one_mul,show exp (R X) = log X from exp_log (log_pos hx₁)] at hp
    exact (pow_le_pow_left₀ (rate_pos ..).le hp.le 14).trans
      (pow_le_pow_right₀ (by unfold R at hr; linarith [log_le_sub_one_of_pos (log_pos hx₁)] : 1 ≤ log X)
        (by decide))
  intro Q hQ hq
  rw [log_mul (by norm_num) (by linarith)]
  have hh : log 2 + log Q ≤ (B+1)*R X := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ R X),
    mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (j:ℝ)+2)]

theorem grid_difference {X Y : ℝ} {m : ℕ} (hx : 2 ≤ X) (hy : Y ≤ X)
    (hm : (m:ℝ) ≤ 2*Y) {i z : ℕ × ℕ} (hi : i ∈ grid m) (hz : z ∈ grid m) :
    |time i - time z| ≤ X^(3:ℝ) := by
  have ht (r : ℕ × ℕ) (hr : r ∈ grid m) : |time r| ≤ X := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hr
    rw [time,abs_le]
    constructor <;> linarith [Nat.cast_lt (α := ℝ) |>.mpr (mem_range.mp h₁),
      Nat.cast_lt (α := ℝ) |>.mpr (mem_range.mp h₂),
      Nat.cast_nonneg (α:=ℝ) r.1,Nat.cast_nonneg (α:=ℝ) r.2]
  rw [Real.rpow_ofNat]
  refine (abs_sub _ _).trans ((add_le_add (ht _ hi) (ht _ hz)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ X^2 by nlinarith) (by linarith : 0 ≤ X)]

end Chowla.Mellin
