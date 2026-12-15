module

public import AffineElliott.RealReduction
public import AffineElliott.LogShort

/-! # The asymptotic formula and inverse theorem for completely multiplicative phases -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α D δ : ℝ}

/-- The separated main term, before dividing by X. -/
def phaseMain (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (X α : ℝ)
    (s : Fin k → PhaseSite) (c : Fin k → Candidate) (w : ℕ → ℂ) (I : Finset ℕ) :=
  (∏ j, (s j).amplitude X (splitScale X α) (c j).H) *
    (arithmeticMean a b M s c w (splitScale X α) * cellIntegral (logPhase a b (fun j => (c j).t)) I)

/-- Section 4 with candidates, at the larger phase threshold, uniformly
over choices in the given box and all admissible cofactor tests. -/
theorem phase_formula (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : Fin k → PhaseSite) (c : Fin k → Candidate),
      (∀ j, (s j).admissible X α) → (∀ j, (c j).fits (s j) X D (fitCost α)) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale X I →
      ‖joint a b (fun j => (s j).value) w I - phaseMain a b M X α s c w I‖ ≤ δ * X := by
  filter_upwards [phase_replacement_uniform hGRH ha hM hα hu hD (half_pos hδ),
    model_asymptotic ha hM hα hu (log_short ha) hD (half_pos hδ)] with X hr hm
  intro s c hs hc w hw I hi
  have h₁ := hr s c hs hc w hw I hi
  have h₂ := hm s c (fun i => ⟨(hc i).1,(hc i).2.1⟩) w hw I hi
  apply (norm_sub_le_norm_sub_add_norm_sub _ (modelJoint a b X α s c w I) _).trans
  rw [show δ*X = δ/2*X + δ/2*X by ring]
  apply add_le_add h₁
  rw [modelJoint,phaseMain,← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (prod_unit_bound (fun j _ =>
    (s j).amplitude_disk _ _ (c j).phase))).trans h₂

theorem model_separation (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) :
    ModelSeparation a b M α :=
  model_separation_of_real ha hM hα hu (log_short ha) (log_decay ha)

/-- Theorem 1.1 for completely multiplicative phases. The periodic weight,
functions, cofactor tests, intervals and cutoffs are all allowed to vary. -/
theorem phase_inverse (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) :
    PhaseInverseAt a b M α := by
  exact phase_reduction hGRH ha hM hα hu (model_separation ha hM hα hu)

end
end AffineElliott
end
