module

public import AffineElliott.TerminalDyad
public import Chowla.Mellin.Archimedean

/-! # Retaining a fixed power through the cofactor estimate -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
set_option linter.concreteInstances false
open Chowla Chowla.Mellin Chowla.Ladder Chowla.Terminal
open Chowla.MarkedArithmetic Chowla.PrimeTwist Chowla.LogWeight
open ErdosGRH
variable {X Z : ℕ → ℝ} {σ : ℕ → Signal} {c α E : ℝ}

/-- A power of the logarithm in the natural coordinates for the prime bands. -/
def power (x α : ℝ) := exp (α*R x)

theorem power_pos (x α : ℝ) : 0 < power x α := exp_pos _

theorem power_large (hα : 0 < α) : Tendsto (fun x => power x α) atTop atTop :=
  tendsto_exp_atTop.comp (R_tendsto.const_mul_atTop hα)

theorem power_eq {x : ℝ} (hx : 1 < x) : power x α = (log x)^α := by
  rw [Real.rpow_def_of_pos (log_pos hx),mul_comm]
  rfl

def PowerTest [Signal] (x U : ℝ) (A : ℕ) :=
  ∀ q : ℕ, [NeZero q] → log q ≤ A * R x →
    ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ x^A →
    ∀ y : ℝ, 0 < y → |log y - log x| ≤ A * R x →
      ‖∑ n ∈ Ioc 0 ⌊y⌋₊, signalAt n * χ n * (n:ℂ)^((t:ℂ)*Complex.I)‖ * U^4 ≤ y

theorem power_test (hx : Tendsto X atTop atTop) (ht : TwistSavings X σ c)
    (hc : 4*α < c) (A : ℕ) :
    ∀ᶠ i in atTop, @PowerTest (σ i) (X i) (power (X i) α) A := by
  obtain ⟨C,hC,h⟩ := ht ((A:ℝ)+1) (by linarith [Nat.cast_nonneg (α:=ℝ) A])
  filter_upwards [h,hx.eventually_gt_atTop 1,(R_tendsto.comp hx).eventually_ge_atTop 1,
    ((power_large (sub_pos.mpr hc)).comp hx).eventually_ge_atTop C] with i hi h₁ hr h₂
  change C ≤ power (X i) (c-4*α) at h₂
  change 1 ≤ R (X i) at hr
  have hl := log_pos h₁
  have h₀ : 0 ≤ (A:ℝ) := Nat.cast_nonneg _
  have hp : C * (power (X i) α)^4 ≤ (log (X i))^c := by
    rw [← power_eq h₁]
    apply (mul_le_mul_of_nonneg_right h₂ (pow_nonneg (power_pos _ _).le 4)).trans
    unfold power
    rw [← exp_natCast_mul,← exp_add]
    exact le_of_eq (congrArg exp (by push_cast; ring))
  intro q hq hq' χ t ht' y hy hy'
  have hm : (q:ℝ) ≤ (log (X i))^((A:ℝ)+1) := by
    apply (log_le_log_iff (by exact_mod_cast NeZero.pos q) (by positivity)).mp
    rw [log_rpow hl]
    change _ ≤ ((A:ℝ)+1) * R (X i)
    linarith
  have hs : X i ^ A ≤ X i ^ ((A:ℝ)+1) := by
    rw [← Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le h₁.le (by linarith)
  have hw : |log y - log (X i)| ≤ ((A:ℝ)+1) * R (X i)^2 := by
    apply hy'.trans
    exact mul_le_mul (by linarith) (by nlinarith) (by linarith) (by positivity)
  rw [signal_twist_sum]
  apply (mul_le_mul_of_nonneg_right (hi q hm χ t (ht'.trans hs) y hy hw)
    (pow_nonneg (power_pos _ _).le 4)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hp hy.le]

section
variable {S : Finset ℕ} {X D Q P H s : ℝ} {j g q A : ℕ}

theorem cofactor_power [σ₀ : Signal] {U : ℝ} (hU : 0 < U) (ht : PowerTest X U A)
    (hX : 0 < X)
    (hS : BandBounds S P D H) (hDQ : D ≤ Q) (act : Acts S)
    (hg : 1 ≤ g) (hg' : (g:ℝ) ≤ Q)
    (hL : ((j:ℝ)+2)*log (2*Q) + 8 ≤ A * R X) (hA : A * R X ≤ log X)
    [NeZero q] (χ : DirichletCharacter ℂ q) (hq : log q ≤ A * R X)
    (hs : |s| ≤ X^A) :
    ‖cofactor S (X/g/Q) j χ s‖ ≤ 8*(X/g/Q)/U^4 := by
  have hg₀ : 0 < g := hg
  have hq₀ : 0 < Q := lt_of_lt_of_le (by positivity) hg'
  have hw (v : Fin j → ↥S) :=
    divided_window hX hg hg' hL hA (divisor_size hS hDQ v).1 (divisor_size hS hDQ v).2
  refine Chowla.LogWeight.marked χ s (by positivity) (pow_pos hU 4) act
    (fun v => (divisor_size hS hDQ v).1) (fun v => (hw v).1) ?_
  intro v y hl hu
  have hy : 0 < y := by linarith [(hw v).1]
  exact ht q hq χ s hs y hy ((hw v).2 y hl hu)

end

end LastBlock

end
end AffineElliott
end
