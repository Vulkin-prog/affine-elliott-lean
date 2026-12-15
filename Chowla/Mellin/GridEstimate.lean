module

public import Chowla.Mellin.Double
public import Chowla.Mellin.Energy
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # A grid estimate for arbitrary bounded prime coefficients

Only the unweighted pair kernel needs prime cancellation. Its inverse
linear tail is squared before summation on the grid.
-/

@[expose] public noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
namespace Chowla.Mellin

variable {m : ℕ} {Y U Q : ℝ}

theorem row_bound (hQ : 0 < Q) (hU : 1 ≤ U) (hY : 0 < Y)
    (b a : ℕ × ℕ → ℝ) (τ : ℝ)
    (ha : ∀ z ∈ grid m, 0 ≤ a z)
    (hp : ∀ z ∈ grid m, a z ≤ 10^7 * Q * (1/(1+|τ + time z|) + 1/U^4))
    (hl : ∀ z ∈ grid m, (b z)^2 ≤ (8*Y/U^4)^2)
    (he : ∑ z ∈ grid m, (b z)^2 ≤ 10^10 * (m:ℝ) * Y^2 * U^2) :
    ∑ z ∈ grid m, (b z)^2 * (a z)^2 ≤ 10^25 * Q^2 * (m:ℝ) * Y^2 / U^6 := by
  have hu := zero_lt_one.trans_le hU
  calc
    _ ≤ ∑ z ∈ grid m, (10^7 * Q)^2 * 2 *
        ((8*Y/U^4)^2 * tailWeight (τ + time z) + (b z)^2 / U^8) := by
      refine sum_le_sum fun z hz => ?_
      have hh := pow_le_pow_left₀ (ha _ hz) (hp _ hz) 2
      refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
      let A := 1/(1+|τ + time z|)
      have hz' : A^2 = tailWeight (τ + time z) := by
        simp only [A, tailWeight, div_pow, one_pow]
      rw [mul_pow, ← hz']
      have hg : (A + 1/U^4)^2 ≤ 2*(A^2 + (1/U^4)^2) := by
        nlinarith [sq_nonneg (A - 1/U^4)]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (sq_nonneg _))
        (sq_nonneg _)).trans ?_
      rw [show ((1:ℝ) / U^4)^2 = 1/U^8 by ring]
      have h₁ := mul_le_mul_of_nonneg_right (hl _ hz) (sq_nonneg A)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_left h₁
        ((b z)^2 / U^8)) (by positivity : 0 ≤ (10^7*Q)^2 * 2))
      exact le_of_eq (by ring)
    _ ≤ (10^7*Q)^2 * 2 * ((8*Y/U^4)^2 * (131072*m) +
          (10^10 * (m:ℝ) * Y^2 * U^2) / U^8) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_div]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (shifted_grid_tail m τ) (sq_nonneg _))
        (div_le_div_of_nonneg_right he (by positivity))) (by positivity)
    _ ≤ _ := by
      field_simp
      have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hU (n:=2))
        (Nat.cast_nonneg (α := ℝ) m)
      linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Arbitrary prime phases are allowed in the first factor. -/
theorem grid_estimate {β : Type*} {T : Finset β} {r : ℝ}
    (hQ : 0 < Q) (hU : 1 ≤ U) (hY : 0 < Y) (hm : (m:ℝ) ≤ 2*Y)
    (hr : 0 ≤ r) (hcard : r * T.card ≤ 2*Q)
    (f : β → ℂ) (e : ℕ × ℕ → β → ℂ) (b : ℕ × ℕ → ℝ)
    (hf : ∀ p ∈ T, ‖f p‖ ≤ 1)
    (hp : ∀ i ∈ grid m, ∀ z ∈ grid m, r * ‖waveKernel T e i z‖ ≤
      10^7 * Q * (1/(1+|-time i + time z|) + 1/U^4))
    (hl : ∀ z ∈ grid m, (b z)^2 ≤ (8*Y/U^4)^2)
    (he : ∑ z ∈ grid m, (b z)^2 ≤ 10^9 * (m:ℝ)^2 * (Y*U^2)) :
    ∑ i ∈ grid m, (r * ‖∑ p ∈ T, f p * e i p‖ * b i)^2 ≤
      m * (10^16 * (Q*Y)/U)^2 := by
  have hu := zero_lt_one.trans_le hU
  have he' : ∑ z ∈ grid m, (b z)^2 ≤ 10^10 * (m:ℝ) * Y^2 * U^2 := by
    refine he.trans ?_
    have h := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ m * (Y*U^2))
    linarith [show (0:ℝ) ≤ m*Y^2*U^2 by positivity]
  have hsum : (∑ i ∈ grid m, (b i)^2 *
        ∑ z ∈ grid m, (b z)^2 * (r * ‖waveKernel T e i z‖)^2) ≤
      (10^10 * (m:ℝ) * Y^2 * U^2) * (10^25 * Q^2 * (m:ℝ) * Y^2 / U^6) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he' (by positivity))
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (row_bound hQ hU hY b (fun z => r * ‖waveKernel T e i z‖) (-time i)
        (fun _ _ => by positivity) (hp i hi) hl he') (sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  refine (scaled_gram (grid m) T e f hf b r).trans ?_
  refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard 2)
    (by positivity)).trans ?_
  field_simp
  nlinarith [sq_nonneg (m:ℝ)]

end Chowla.Mellin
