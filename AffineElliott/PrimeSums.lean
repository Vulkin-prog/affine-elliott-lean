module

public import AffineElliott.PrimeInterval

/-! # Lemma 3.1 with a cubic logarithm and explicit constants -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
open Chowla.PrimeTwist (conductorLog two_le_conductorLog)

/-- A polynomial range for the modulus and frequency incurs only a constant
factor inside the enlarged logarithm. -/
theorem conductor_polynomial {q : ℕ} [NeZero q] {t D A X : ℝ} (hX : 2 ≤ X)
    (hA : 0 ≤ A) (hD : 2 ≤ D) (hd : D ≤ X^2)
    (hq : (q:ℝ) ≤ X^A) (ht : |t| ≤ X^A) :
    conductorLog q t (2*D) ≤ (2*A+7)*log X := by
  have hx : 0 < X := by linarith
  have ha := one_le_rpow (show 1 ≤ X by linarith) hA
  have hq' : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hd' : 2*D+6 ≤ 4*X^2 := by nlinarith
  unfold conductorLog
  calc
    _ ≤ log (4 * X^A * (2*X^A) * (4*X^2)) := by
      apply log_le_log (by positivity)
      gcongr
      linarith
    _ = log (2^5 * (X^A)^2 * X^2) := by congr 1; ring
    _ = 5*log 2 + 2*(A*log X) + 2*log X := by
      rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
        log_pow,log_pow,log_pow,log_rpow hx]
      norm_num
    _ ≤ _ := by linarith [log_le_log (by norm_num) hX]

/-- Lemma 3.1. The complex main term is present precisely for principal
characters, including imprimitive ones. Both endpoints can be chosen
independently. This version saves one power of log X. -/
theorem prime_sums (hGRH : DirichletLNonvanishingRightOfHalf)
    {A X D a b t : ℝ} (hA : 0 ≤ A) (hX : 2 ≤ X) (hD : 2 ≤ D) (hd : D ≤ X^2)
    (ha : D ≤ a) (hab : a ≤ b) (hb : b ≤ 2*D) {S : Finset ℕ}
    (hS : IntervalPoints a b S) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : (q:ℝ) ≤ X^A) (ht : |t| ≤ X^A) :
    ‖(∑ p ∈ S with p.Prime, χ p * (p:ℂ)^((t:ℂ)*Complex.I)) -
      (if χ = 1 then (1:ℂ) else 0) *
        (∫ v in a..b, (v:ℂ)^((t:ℂ)*Complex.I) / (log v:ℂ))‖ ≤
      144012 * (2*A+7)^3 * √D * (log X)^3 := by
  have hC := two_le_conductorLog (N:=q) t (show 1 ≤ 2*D by linarith)
  refine (prime_interval hGRH χ t hD ha hab hb hS).trans ?_
  calc
    _ ≤ 144012 * √D * ((2*A+7)*log X)^3 := by
      have : 0 ≤ conductorLog q t (2*D) := by linarith
      gcongr
      exact conductor_polynomial hX hA hD hd hq ht
    _ = _ := by ring

/-- The prime-sum assertion in isolation, without any zero hypothesis. -/
def PrimeSumsStatement : Prop :=
  ∀
    {A X D a b t : ℝ} (_hA : 0 ≤ A) (_hX : 2 ≤ X) (_hD : 2 ≤ D) (_hd : D ≤ X^2)
    (_ha : D ≤ a) (_hab : a ≤ b) (_hb : b ≤ 2*D) {S : Finset ℕ}
    (_hS : IntervalPoints a b S) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (_hq : (q:ℝ) ≤ X^A) (_ht : |t| ≤ X^A),
    ‖(∑ p ∈ S with p.Prime, χ p * (p:ℂ)^((t:ℂ)*Complex.I)) -
      (if χ = 1 then (1:ℂ) else 0) *
        (∫ v in a..b, (v:ℂ)^((t:ℂ)*Complex.I) / (log v:ℂ))‖ ≤
      144012 * (2*A+7)^3 * √D * (log X)^3

theorem prime_sums_input (hGRH : DirichletLNonvanishingRightOfHalf) :
    PrimeSumsStatement :=
  @prime_sums hGRH

end
end AffineElliott
end
