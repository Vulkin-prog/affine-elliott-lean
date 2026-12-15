/- Modified for complex arrays and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.Mellin.BlockTwists
public import Chowla.Levels.Marks
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Ordered tuple marks and the sharp Dirichlet polynomial

Repeated primes are retained. After removing the full tuple product,
the reciprocal weights sum to the exact normalizing factor.
-/

@[expose] public noncomputable section
open Finset Filter Complex
open Chowla.Mellin
namespace Chowla.LogWeight


open Chowla.Levels
set_option linter.concreteInstances false
variable [σ₀ : Signal] {q j : ℕ} {S : Finset ℕ} {U Y : ℝ}

def divisor (v : Fin j → ↥S) : ℕ := ∏ i, (v i : ℕ)

omit σ₀ in
theorem reciprocal (S : Finset ℕ) (j : ℕ) :
    (∑ v : Fin j → ↥S, (divisor v : ℝ)⁻¹) = Band.mass S ^ j := by
  have he : Band.mass S = ∑ p : ↥S, ((p:ℕ):ℝ)⁻¹ := by
    rw [Band.mass, ← sum_attach, attach_eq_univ]
    simp only [one_div]
  calc
    _ = ∏ _i : Fin j, ∑ p : ↥S, ((p:ℕ):ℝ)⁻¹ := by
      rw [Fintype.prod_sum]
      simp only [divisor, Nat.cast_prod, prod_inv_distrib]
    _ = _ := by rw [← he, prod_const, card_univ, Fintype.card_fin]

theorem expansion (χ : DirichletCharacter ℂ q) (s : ℝ) (S : Finset ℕ) (j a b : ℕ) :
    (∑ n ∈ Icc a b, signalAt n * χ n * (Band.ν S j n:ℂ) * (n:ℂ)^((s:ℂ)*I)) =
    (((Band.mass S)⁻¹ ^ j : ℝ):ℂ) *
      ∑ v : Fin j → ↥S, ∑ n ∈ Icc a b with divisor v ∣ n, twisted χ s n := by
  simp_rw [sum_filter]
  rw [sum_comm (s := (univ : Finset (Fin j → ↥S))), mul_sum]
  refine sum_congr rfl fun n _ => ?_
  have he : (Band.count S j n : ℂ) * twisted χ s n =
      ∑ v : Fin j → ↥S, if divisor v ∣ n then twisted χ s n else 0 := by
    rw [Band.count, ofReal_sum, sum_mul]
    refine sum_congr rfl fun v _ => ?_
    unfold divisor
    split <;> simp
  rw [← he, Band.ν, ofReal_mul]
  unfold twisted
  ring

theorem marked (χ : DirichletCharacter ℂ q) (s : ℝ) (hY : 0 < Y) (hU : 0 < U)
    (act : Acts S)
    (hd : ∀ v : Fin j → ↥S, 0 < divisor v)
    (hx : ∀ v : Fin j → ↥S, 8 ≤ Y / divisor v)
    (h : ∀ v : Fin j → ↥S, ∀ y : ℝ, Y/divisor v/8 ≤ y → y ≤ 4*(Y/divisor v) →
      ‖∑ n ∈ Ioc 0 ⌊y⌋₊, twisted χ s n‖ * U ≤ y) :
    ‖Mellin.cofactor S Y j χ s‖ ≤ 8*Y/U := by
  have hdv (v : Fin j → ↥S) :
      ‖∑ n ∈ block Y 4 with divisor v ∣ n, twisted χ s n‖ ≤
        (divisor v:ℝ)⁻¹ * (8*Y/U) := by
    refine (multiples_block χ s (hd v) (act.prod univ v) hY).trans ?_
    exact (block_of_prefix _ (hx v) hU (h v)).trans_eq (by ring)
  have he : cofactor S Y j χ s = ∑ n ∈ block Y 4,
      signalAt n * χ n * (Band.ν S j n:ℂ) * (n:ℂ)^((s:ℂ)*I) :=
    sum_congr rfl fun n hn => by
      rw [Mellin.coeff, PrimeTwist.Spectrum.osc_log_nat s (block_pos hY hn).ne']
  have hm : 0 ≤ Band.mass S := sum_nonneg fun i _ => by positivity
  have hm' : ((Band.mass S)⁻¹)^j * Band.mass S ^ j ≤ 1 := by
    rw [inv_pow]
    by_cases h₀ : Band.mass S ^ j = 0
    · simp [h₀]
    exact (inv_mul_cancel₀ h₀).le
  rw [he, block, expansion, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (norm_sum_le_of_le _ (fun v _ => hdv v))
    (by positivity)).trans ?_
  rw [← sum_mul, reciprocal, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hm'

end Chowla.LogWeight
