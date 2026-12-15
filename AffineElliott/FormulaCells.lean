module

public import AffineElliott.GeneralArithmetic
public import AffineElliott.GeneralReplacement

/-! # The asymptotic formula for general sites over the unit cells -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α D ε δ X : ℝ}
  {I : Finset ℕ}

def generalFactor (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (X α : ℝ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) :=
  (∏ j, (s j).amplitude X (splitScale X α) (c j).H) *
    generalArithmetic a b M s c w (splitScale X α)

theorem generalFactor_bound (ha : Forms a b) (hM : 0 < M) (hα : 0 < α)
    (hD : 1 ≤ D) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : Fin k → GeneralSite) (c : Fin k → Candidate),
      (∀ i, (s i).admissible X α) → (∀ i, (c i).inBox X D) →
      ∀ w : ℕ → ℂ, Weight M w → ‖generalFactor a b M X α s c w‖ ≤ 1 := by
  filter_upwards [short_modulus hD hα,tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with X h hl hx s c hs hc w hw
  rw [generalFactor,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (prod_unit_bound fun j _ =>
    (s j).amplitude_bound hx (GeneralSite.split_le (hs j) hα hl) (c j).phase)).trans
  exact general_arithmetic_bound ha hM hw s (fun j => (h _ (c j).pos (hc j).1).1)

theorem general_wave (ha : Forms a b) (s : Fin k → GeneralSite) (c : Fin k → Candidate)
    (z : ℝ) (w : ℕ → ℂ) (hX : (formSize a b:ℝ) ≤ X) (hi : InScale X I) :
    joint a b (fun j => (s j).approx X z (c j).H) w I =
      (∏ j, (s j).amplitude X z (c j).H) *
      joint a b (fun j => positivePart ((s j).finitePart (c j) z))
        (fun n => w n * wave (logPhase a b (fun j => (c j).t)) n) I := by
  rw [joint,joint,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hp (i) := (mem_Ioc.mp (lin_in_scale ha hX hi n hn i)).1
  simp only [GeneralSite.approx,logWave_integer _ hp,positivePart,fun i => (hp i).ne',
    ite_false,GeneralSite.assemble,prod_mul_distrib]
  ring

theorem general_model_asymptotic (ha : Forms a b) (hM : 0 < M) (hα : 0 < α)
    (hu : α ≤ 1) (hD : 1 ≤ D) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : Fin k → GeneralSite) (c : Fin k → Candidate),
      (∀ i, (s i).admissible X α) → (∀ i, (c i).inBox X D) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale X I →
      ‖joint a b (fun j => (s j).approx X (splitScale X α) (c j).H) w I -
        generalFactor a b M X α s c w * cellIntegral (logPhase a b (fun j => (c j).t)) I‖ ≤
          δ * X := by
  obtain ⟨η,hη,h⟩ := log_short ha D hD
  filter_upwards [h,short_transfer ha hM hu D hη hδ,short_modulus hD hα,
    eventually_ge_atTop (formSize a b:ℝ),eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop 1] with X hv he hl hx hx' hL
  intro s c hs hc w hw I hi
  let t := fun i => (c i).t
  have hq (j) := (hl _ (c j).pos (hc j).1).1
  rw [general_wave ha s c _ w hx hi,generalFactor,mul_assoc,← mul_sub,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (prod_unit_bound fun i _ =>
    (s i).amplitude_bound (zero_lt_one.trans_le hx') (GeneralSite.split_le (hs i) hα hL) (c i).phase)).trans
  exact he w _ hw (fun _ => (wave_norm _ _).le) I hi _
    ((cellIntegral_bound _ I).trans (hi.card_le hx')) (hv t (fun i => (hc i).2) I hi)
    _ (fun i => (c i).pos) (fun i => (hc i).1) _ _
    (fun i => (s i).finite_match (c i) (hq i))
    _ (general_arithmetic_residue ha hM hw s hq)

/-- The formula with a uniform error over the cells of any dyadic interval. -/
theorem cell_formula (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    (he : 2*ε < fitCost α) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : Fin k → GeneralSite) (c : Fin k → Candidate),
      (∀ j, (s j).admissible X α) → (∀ j, (c j).matchesSite (s j) X D ε) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale X I →
      ‖joint a b (fun j => (s j).value) w I -
        generalFactor a b M X α s c w * cellIntegral (logPhase a b (fun j => (c j).t)) I‖ ≤
          δ * X := by
  filter_upwards [general_replacement hGRH ha hM hα hu hD he (half_pos hδ),
    general_model_asymptotic ha hM hα hu hD (half_pos hδ)] with X hr hm s c hs hc w hw I hi
  have h₁ := hr s c hs hc w hw I hi
  have h₂ := hm s c hs (fun j => (hc j).1) w hw I hi
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

end
end AffineElliott
end
