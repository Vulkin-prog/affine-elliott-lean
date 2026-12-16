module

public import Chowla.MarkedGraph.Graph

/-! # Charging the complete divisor weight to the arithmetic factor -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla
open Chowla.Levels.Band
open Chowla.MarkedGraph
set_option linter.concreteInstances false
variable [σ₀ : Signal]
variable {P U : Finset ℕ} {Q η R : ℝ} {X h j M : ℕ} {A : ℕ → ℂ}

/-- With an unweighted second factor, no equidistribution on the
cofactor windows is needed. The first factor is global. -/
theorem plain_cs (P U : Finset ℕ) (j M : ℕ) (A : ℕ → ℂ) :
    ‖∑ m ∈ Ico 1 M, signalAt m * ν P j m * comb U A m‖^2 ≤
      (∑ m ∈ Ico 1 M, (ν P j m)^2) * energy M (ν P 0) U A := by
  let f (m : ℕ) := signalAt m * ν P j m * comb U A m
  have he (m : ℕ) (_ : m ∈ Ico 1 M) :
      ‖f m‖^2 ≤ (ν P j m)^2 * (ν P 0 m * ‖comb U A m‖^2) := by
    unfold f
    rw [norm_mul,norm_mul,Complex.norm_of_nonneg (nu_nonneg ..),nu_zero,one_mul,←mul_pow]
    have hn := nu_nonneg P j m
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (nu_nonneg P j m) (signalAt_bound m)) (norm_nonneg _)) 2
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => sq_nonneg _)
      (fun _ _ => mul_nonneg (nu_nonneg ..) (sq_nonneg _)) he)

/-- The loss in the correlation threshold is just the root mean square
of the first mark. The energy on the right uses the constant weight. -/
theorem plain_energy (act : Acts U) (a : Scale X h Q) (g : Primes P U Q)
    (hs : ∀ n, 3*X ≤ n → A n = 0) (hη : 0 < η) (hR : 0 < R)
    (hm : ∑ n ∈ Ico 1 (length X Q), (ν P j n)^2 ≤ (length X Q:ℝ)*R^2)
    (hb : η*R*X ≤ ‖total P U j X A‖) :
    η^2 * X * (U.card:ℝ)^2 ≤ 16*Q * energy (length X Q) (ν P 0) U A := by
  let E := energy (length X Q) (ν P 0) U A
  have he : 0 ≤ E := energy_nonneg ..
  have hQ := a.qpos
  have hX : 0 < (X:ℝ) := Nat.cast_pos.mpr a.xpos
  have h₁ : η*R*X*U.card ≤ 2*Q * (mass U * ‖total P U j X A‖) := by
    linarith only [mul_le_mul hb (g.mass_lo hQ) (by positivity) (norm_nonneg _)]
  have h₂ : (mass U * ‖total P U j X A‖)^2 ≤ length X Q * R^2 * E := by
    rw [← Complex.norm_of_nonneg g.mass_pos.le, ← norm_mul, cofactor act a g hs]
    exact (plain_cs P U j _ A).trans (mul_le_mul_of_nonneg_right hm he)
  have h₃ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (2*Q)^2 by positivity)
  have h₅ := mul_le_mul_of_nonneg_right a.length_hi (show 0 ≤ Q*R^2*E by positivity)
  change _ ≤ 16*Q * E
  apply le_of_mul_le_mul_left _ (show 0 < (X:ℝ)*R^2 by positivity)
  linarith only [h₃,h₄,h₅]

end LastBlock

end
end AffineElliott
end
