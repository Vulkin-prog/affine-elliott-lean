module

public import AffineElliott.Cycle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Logarithmic phases, cell integrals and short-period tests -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory intervalIntegral

variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X η : ℝ}

/-- Complex exponential of a real phase. -/
def wave (φ : ℝ → ℝ) (x : ℝ) := Complex.exp ((φ x : ℂ) * Complex.I)

theorem wave_norm (φ : ℝ → ℝ) (x : ℝ) : ‖wave φ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

def logPhase (a : Fin k → ℕ) (b : Fin k → ℤ) (t : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∑ i, t i * log ((a i:ℝ)*x + (b i:ℝ))

/-- Integral over the union of unit cells with left endpoints in I. -/
def cellIntegral (φ : ℝ → ℝ) (I : Finset ℕ) : ℂ :=
  ∑ n ∈ I, ∫ x in (n:ℝ)..(n+1:ℝ), wave φ x

theorem cell_bound (φ : ℝ → ℝ) (n : ℕ) :
    ‖∫ x in (n:ℝ)..(n+1:ℝ), wave φ x‖ ≤ 1 := by
  apply (norm_integral_le_of_norm_le_const (fun x _ => (wave_norm φ x).le)).trans
  simp

theorem cellIntegral_bound (φ : ℝ → ℝ) (I : Finset ℕ) : ‖cellIntegral φ I‖ ≤ I.card :=
  (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 (fun n _ => cell_bound φ n)).trans_eq
    (by simp))

/-- A saving for a single real-phase sum against every short-period test.
The main term J is unnormalized. -/
def ShortTest (X η : ℝ) (v : ℕ → ℂ) (I : Finset ℕ) (J : ℂ) :=
  ∀ P : ℕ, 0 < P → (P:ℝ) ≤ X^η → ∀ u : ℕ → ℂ, Weight P u →
    ‖(∑ n ∈ I, u n * v n) - cycle P u * J‖ ≤ X / (X^η)^2

/-- Quantitative short-period estimate of Section 4. -/
def LogShort (a : Fin k → ℕ) (b : Fin k → ℤ) :=
  ∀ A : ℝ, 1 ≤ A → ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℝ in atTop,
    ∀ t : Fin k → ℝ, (∀ j, |t j| ≤ X^A) → ∀ I : Finset ℕ, InScale X I →
    ShortTest X η (fun n => wave (logPhase a b t) n) I (cellIntegral (logPhase a b t) I)

/-- Decay of the normalized integral away from the joint resonance region. -/
def LogDecay (a : Fin k → ℕ) (b : Fin k → ℤ) :=
  ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ X : ℝ in atTop,
    ∀ t : Fin k → ℝ, ∀ I : Finset ℕ, InScale X I →
    δ * X ≤ ‖cellIntegral (logPhase a b t) I‖ → Resonance (beta a b) t X R

end
end AffineElliott
end
