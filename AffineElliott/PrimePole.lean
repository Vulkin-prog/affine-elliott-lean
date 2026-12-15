module

public import AffineElliott.PrimeIntegral
public import Chowla.PrimeTwist.PrimeSum

/-! # Keeping the principal residue through sharp differencing and removal of prime powers -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/- The prefix calculation adapts Vojdanovski's norm_log_prime_sum and
norm_twisted_sum and the higher prime power estimate in Uniform.lean.
The pole is retained as a complex number. See NOTICE. -/

open ErdosGRH Chowla.PrimeTwist
open scoped ArithmeticFunction.vonMangoldt

/-- Unit smoothing of the primitive of the phase costs at most one.
The bound is independent of the frequency, even when it dwarfs x. -/
theorem pole_discrepancy (t : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(kernel x 1 ((t:ℂ)*Complex.I+1) - 1/((t:ℂ)*Complex.I+1)) -
      ∫ v in (1:ℝ)..x, powerPhase t v‖ ≤ 1 := by
  let s : ℂ := (t:ℂ)*Complex.I+1
  have hs : 0 < s.re := by simp [s]
  have hu : ∀ w ∈ Set.uIoc x (x+1),
      ‖1/s * (w:ℂ)^s - 1/s * (x:ℂ)^s‖ ≤ 1 := by
    rw [Set.uIoc_of_le (by linarith)]
    intro w hw
    rw [show 1/s * (w:ℂ)^s - 1/s * (x:ℂ)^s = ∫ v in x..w, powerPhase t v by
      rw [powerPhase_integral]
      dsimp [s]
      ring]
    exact (powerPhase_integral_norm t (by linarith) hw.1.le).trans (by linarith [hw.2])
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hu
  rw [intervalIntegral.integral_sub
    ((intervalIntegral.intervalIntegrable_cpow' (by linarith : -1 < s.re)).const_mul _)
    intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    add_sub_cancel_left,one_smul,abs_one,mul_one] at h
  rw [kernel_eq_integral (by linarith) one_pos hs,Complex.ofReal_one,one_mul,
    powerPhase_integral,Complex.ofReal_one,Complex.one_cpow]
  change ‖1/s * (∫ w in x..x+1, (w:ℂ)^s) - 1/s - ((x:ℂ)^s-1)/s‖ ≤ 1
  convert h using 2
  ring

theorem remove_powers {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ Λ n)
    {x : ℕ} (hx : 1 ≤ x) (z : ℂ) :
    ‖(∑ n ∈ Icc 1 x with n.Prime, c n) - z‖ ≤
      ‖(∑ n ∈ Icc 1 x, c n) - z‖ + 2 * √x * log x := by
  have h := Chebyshev.psi_sub_theta_le (x := (x : ℝ)) (by exact_mod_cast hx)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
  rw [eq_sub_of_add_eq (sum_filter_add_sum_filter_not (Icc 1 x) Nat.Prime c), sub_right_comm]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  exact (norm_sum_le_of_le _ fun n _ => hc n).trans h

variable {q : ℕ} [NeZero q]

/-- A log-weighted prime prefix with its principal integral subtracted. -/
theorem sharp_prime_prefix (hGRH : DirichletLNonvanishingRightOfHalf)
    (χ : DirichletCharacter ℂ q) (t : ℝ) {x : ℕ} {X : ℝ} (hx : 1 ≤ x) (hxX : (x:ℝ) ≤ X) :
    ‖(∑ n ∈ Icc 1 x with n.Prime, AffineElliott.twist χ t n * (log n:ℂ)) -
      (if χ = 1 then (1:ℂ) else 0) * (∫ v in (1:ℝ)..(x:ℝ), powerPhase t v)‖ ≤
      1 + 9000 * √(X + 1) * (conductorLog q t X) ^ 3 * log (X + 6) := by
  have hI := bridgeInput_entireL χ (fun _ hs => entireL_ne_zero_of_GRH hGRH χ hs)
  have hx' : 1 ≤ (x:ℝ) := by exact_mod_cast hx
  have hL := two_le_conductorLog (N := q) t (hx'.trans hxX)
  have hδ : 0 < (conductorLog q t X)⁻¹ := inv_pos.mpr (by linarith)
  have hδ₂ : (conductorLog q t X)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hL
  have hest := twistedEngine hI t hx' one_pos hδ hδ₂
  rw [psi1_diff_one,Complex.ofReal_one,div_one,div_one] at hest
  let a := fun n : ℕ => χ n * (Λ n : ℂ)
  have heq : (∑ n ∈ Icc 1 x with n.Prime, AffineElliott.twist χ t n * (log n:ℂ)) =
      ∑ n ∈ Icc 1 x with n.Prime, Chowla.PrimeTwist.twist a t n := by
    refine sum_congr rfl (fun n hn => ?_)
    simp only [AffineElliott.twist, Chowla.PrimeTwist.twist, phase, a,
      ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hn).2]
    ring
  rw [heq]
  refine (remove_powers (coeff_twist hI.coeff_le t) hx _).trans ?_
  rw [add_comm 1 (9000 * _ * _ * _)]
  let pole := (if χ = 1 then (1:ℂ) else 0) *
    (kernel x 1 ((t:ℂ)*Complex.I+1) - 1/((t:ℂ)*Complex.I+1))
  refine (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ pole _) le_rfl).trans ?_
  rw [add_right_comm]
  refine add_le_add ((add_le_add hest le_rfl).trans (conductorLog_prefix t hx' hxX)) ?_
  unfold pole
  rw [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by split <;> simp)).trans (pole_discrepancy t hx')

end
end AffineElliott
end
