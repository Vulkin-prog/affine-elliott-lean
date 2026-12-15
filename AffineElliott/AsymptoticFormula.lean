module

public import AffineElliott.FormulaCells
public import AffineElliott.WindowIntegral

/-! # Theorem 4.1 on arbitrary real intervals, with both endpoint conventions -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α D ε δ : ℝ}

theorem logPhase_measurable (a : Fin k → ℕ) (b : Fin k → ℤ) (t : Fin k → ℝ) :
    Measurable (logPhase a b t) := by
  unfold logPhase
  fun_prop

/-- Theorem 4.1, candidate case. The box can be enlarged as in the paper,
and any fixed distance coefficient below half the phase threshold works. -/
theorem asymptotic_formula (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    (he : 2*ε < fitCost α) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : Fin k → GeneralSite) (c : Fin k → Candidate),
      (∀ j, (s j).admissible X α) → (∀ j, (c j).matchesSite (s j) X D ε) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ u v : ℝ, X ≤ u → u ≤ v → v ≤ 2*X →
      ∀ I : Finset ℕ, IntervalPoints u v I →
      ‖joint a b (fun j => (s j).value) w I / (X:ℂ) -
        generalFactor a b M X α s c w *
        ((∫ x in u..v, wave (logPhase a b (fun j => (c j).t)) x) / (X:ℂ))‖ ≤ δ := by
  filter_upwards [cell_formula hGRH ha hM hα hu hD he (half_pos hδ),
    generalFactor_bound ha hM hα hD,eventually_gt_atTop 0,eventually_ge_atTop (4/δ)]
    with X hc hf hx hh s c hs hfit w hw u v hl huv hr I hi
  have h := hc s c hs hfit w hw I (hi.inScale hl hr)
  have h₁ := cell_endpoints (logPhase_measurable a b (fun j => (c j).t)) hx.le hl hr huv hi
  have h₂ := hf s c hs (fun i => (hfit i).1) w hw
  rw [← mul_div_assoc,← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,
    div_le_iff₀ hx]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h ?_).trans
    (show δ/2*X + 2 ≤ δ*X by linarith [(div_le_iff₀ hδ).mp hh]))
  rw [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h₂).trans h₁

/-- The precise search region (choose), for any simultaneous choice of candidates. -/
theorem standard_formula (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : Fin k → GeneralSite) (c : Fin k → Candidate),
      (∀ j, (s j).admissible X α) → (∀ j, (c j).standard (s j) k X α) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ u v : ℝ, X ≤ u → u ≤ v → v ≤ 2*X →
      ∀ I : Finset ℕ, IntervalPoints u v I →
      ‖joint a b (fun j => (s j).value) w I / (X:ℂ) -
        generalFactor a b M X α s c w *
        ((∫ x in u..v, wave (logPhase a b (fun j => (c j).t)) x) / (X:ℂ))‖ ≤ δ := by
  have hD : (1:ℝ) ≤ k+1 := by simp
  have he : 2 * (fitCost α/4) < fitCost α := by linarith [fitCost_pos hα]
  filter_upwards [asymptotic_formula hGRH ha hM hα hu hD he hδ,
    tendsto_log_atTop.eventually_ge_atTop 1] with X h hl s c hs hc
  exact h s c hs (fun j => (hc j).matches hl)

end
end AffineElliott
end
