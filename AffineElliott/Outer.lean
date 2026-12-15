module

public import AffineElliott.ShiftSampling
public import Chowla.Ladder.Array

/-! # Single arrays, exact dilation and the logarithmic range of the tests -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla (Signal signalAt)
open Chowla.Ladder (Spot R)

/-- The prime identities in Proposition 2.1. Only the phases of the individual
primes are used here. No compatibility between different outer indices is needed. -/
def PrimeAction (X : ℕ → ℝ) (s : ℕ → Signal) (γ : ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ p : ℕ, p.Prime → (p:ℝ) ≤ exp ((log (X i))^γ) →
    ∀ n : ℕ, 0 < n → (s i).value (p*n) = (s i).phase p * (s i).value n

/-- The uniform estimate (twist) in Proposition 2.1. We write the logarithm of
a ratio as a difference, and clear the normalizing factor y. -/
def TwistSavings (X : ℕ → ℝ) (s : ℕ → Signal) (c : ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
    ∀ q : ℕ, [NeZero q] → (q:ℝ) ≤ (log (X i))^A →
    ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ (X i)^A →
    ∀ y : ℝ, 0 < y → |log y - log (X i)| ≤ A * (R (X i))^2 →
    ‖∑ n ∈ Ioc 0 ⌊y⌋₊, (s i).value n * χ n * (n:ℂ)^((t:ℂ)*Complex.I)‖ ≤
      C * y / (log (X i))^c

/-- The two analytic hypotheses for a sequence of arrays. -/
def ArrayControl (X : ℕ → ℝ) (s : ℕ → Signal) : Prop :=
  Tendsto X atTop atTop ∧ (∃ γ : ℝ, 0 < γ ∧ PrimeAction X s γ) ∧
    ∃ c : ℝ, 0 < c ∧ TwistSavings X s c

variable {X : ℕ → ℝ} {s : ℕ → Signal} {γ c : ℝ}

/-- Product extension of the phase at each fixed positive integer, even if the
original phases were specified on primes alone. -/
theorem fixed_action_of_primes {r : ℕ → ℕ → ℂ}
    (hp : ∀ p : ℕ, p.Prime → ∃ w : ℕ → ℂ, ∀ᶠ i in atTop,
      ‖w i‖ = 1 ∧ ∀ n, 0 < n → r i (p*n) = w i * r i n) :
    ∃ ω, FixedDilations r ω := by
  have h (d : ℕ) : ∃ w : ℕ → ℂ, 0 < d → ∀ᶠ i in atTop,
      ‖w i‖ = 1 ∧ ∀ n, 0 < n → r i (d*n) = w i * r i n := by
    induction d using Nat.recOnMul with
    | zero => exact ⟨1, by omega⟩
    | one => exact ⟨1, by simp⟩
    | prime p h => exact (hp p h).imp fun _ hw _ => hw
    | mul a b ha hb =>
      obtain ⟨u,hu⟩ := ha
      obtain ⟨v,hv⟩ := hb
      refine ⟨fun i => u i * v i,fun hd => ?_⟩
      obtain ⟨ha',hb'⟩ := show 0 < a ∧ 0 < b from by
        constructor <;> by_contra! hz <;> simp [show _ = 0 from Nat.eq_zero_of_le_zero hz] at hd
      filter_upwards [hu ha',hv hb'] with i h₁ h₂
      refine ⟨by rw [norm_mul,h₁.1,h₂.1,one_mul],fun n hn => ?_⟩
      rw [Nat.mul_assoc,h₁.2 _ (Nat.mul_pos hb' hn),h₂.2 n hn,mul_assoc]
  choose w hw using h
  exact ⟨fun i d => w d i,hw⟩

theorem prime_action_fixed (hX : Tendsto X atTop atTop)
    (hγ : 0 < γ) (h : PrimeAction X s γ) :
    ∃ ω, FixedDilations (fun i => (s i).value) ω := by
  apply fixed_action_of_primes
  intro p hp
  have he := tendsto_exp_atTop.comp ((tendsto_rpow_atTop hγ).comp (tendsto_log_atTop.comp hX))
  refine ⟨fun i => (s i).phase p,?_⟩
  filter_upwards [h,he.eventually_ge_atTop p] with i hi hl
  exact ⟨@Signal.unit (s i) p,hi p hp hl⟩

theorem eventually_log_multiple {γ : ℝ} (hγ : 0 < γ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ X : ℝ in atTop, A * R X ≤ (log X)^γ := by
  have ho := (isLittleO_log_rpow_rpow_atTop 1 hγ).def (inv_pos.mpr hA)
  filter_upwards [tendsto_log_atTop.eventually ho,
    tendsto_log_atTop.eventually_gt_atTop 0] with x hx hl
  change ‖log (log x) ^ (1:ℝ)‖ ≤ A⁻¹ * ‖(log x)^γ‖ at hx
  rw [rpow_one,norm_of_nonneg (rpow_nonneg hl.le γ),← div_eq_inv_mul] at hx
  exact (mul_comm _ _).le.trans ((le_div_iff₀ hA).mp ((le_abs_self _).trans hx))

/-- Base changes by a fixed power of log X preserve the two logarithmic
scales. Both comparisons hold uniformly for all such changes. -/
theorem nearby_logs (A : ℕ) : ∀ᶠ X : ℝ in atTop,
    ∀ x : ℝ, 1 < x → |log x - log X| ≤ A * R X →
      log X / 2 ≤ log x ∧ log x ≤ 2 * log X ∧ R x ≤ 2 * R X := by
  filter_upwards [eventually_log_multiple (γ:=1) zero_lt_one
      (A:=2*(A:ℝ)+1) (by positivity),
    Chowla.Ladder.R_tendsto.eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_gt_atTop 0] with X h hR hX
  rw [rpow_one] at h
  intro x hx hd
  rw [abs_le] at hd
  have hu : log x ≤ 2 * log X := by linarith
  refine ⟨by linarith,hu,?_⟩
  have hh := Real.log_le_log (log_pos hx) hu
  rw [log_mul (by norm_num) hX.ne'] at hh
  unfold R at *
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end
end AffineElliott
end
