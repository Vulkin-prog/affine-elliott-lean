module

public import AffineElliott.LargeModel

/-! # Precisely which part of the model sum suffices for the phase inverse theorem -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α : ℝ}

/-- A consequence of the two real-phase estimates in Section 4, formulated
as a proposition. It asks for no information on the arithmetic parameters. -/
def ModelSeparation (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (α : ℝ) :=
  ∀ D : ℝ, 1 ≤ D → ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 1 ≤ R ∧
    ∀ᶠ X : ℝ in atTop, ∀ (s : Fin k → PhaseSite) (c : Fin k → Candidate),
      (∀ i, (c i).inBox X D) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale X I →
      δ * X ≤ ‖rawModel a b s c (splitScale X α) w I‖ →
      Resonance (beta a b) (fun i => (c i).t) X R ∧
      δ/4 ≤ ‖arithmeticMean a b M s c w (splitScale X α)‖

/-- The phase version allows arbitrary tests of the rough cofactor. -/
def PhaseInverseAt (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (α : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 1 ≤ K ∧
    ∀ᶠ X : ℝ in atTop, ∀ r : PhaseInstance a b M α δ X,
      Simultaneous (beta a b) (fun i => (r.site i).f) (fun i => (r.site i).cutoff) X K

theorem Resonance.enlarge {v t : Fin k → ℝ} {X K C : ℝ}
    (h : Resonance v t X K) (hx : 0 ≤ X) (he : K ≤ C) : Resonance v t X C :=
  fun l => (h l).trans (mul_le_mul_of_nonneg_right he (pow_nonneg hx _))

theorem Close.enlarge {f : ℕ → ℂ} {y t K C : ℝ} (h : Close f y K t) (he : K ≤ C) :
    Close f y C t := by
  obtain ⟨q,hq,hq',χ,hχ,hd⟩ := h
  exact ⟨q,hq,hq'.trans he,χ,hχ,hd.trans he⟩

theorem phase_reduction (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hsep : ModelSeparation a b M α) : PhaseInverseAt a b M α := by
  intro δ hδ
  obtain ⟨D,hD,h⟩ := large_model hGRH ha hM hα hu hδ
  obtain ⟨R,hR,hr⟩ := hsep D hD _ (half_pos hδ)
  obtain ⟨C,hC,hc⟩ := model_corrections hGRH ha hM hα
    (show 0 < δ/2/4 by positivity)
  let K := max C (R + perturbationCost (beta a b))
  refine ⟨K,hC.trans (le_max_left _ _),?_⟩
  filter_upwards [h,hr,hc,eventually_ge_atTop 1] with X he hs hf hx r
  obtain ⟨c,hfit,hl,hm⟩ := he r
  obtain ⟨ht,ha'⟩ := hs r.site c (fun i => ⟨(hfit i).1,(hfit i).2.1⟩)
    r.w r.periodic r.I r.interval hl
  have e := hf r.site c r.w r.periodic r.admissible ha'
    (fun i => (by linarith : δ/2/4 ≤ δ/4).trans (hm i))
  choose τ hτ hd using fun i => (e i).2
  refine ⟨fun j => (c j).t+τ j,(resonance_add hx ht hτ).enlarge
    (zero_le_one.trans hx) (le_max_right _ _),fun i => ?_⟩
  have hK : C ≤ K := le_max_left _ _
  exact ⟨(c i).q,(c i).pos,(e i).1.trans hK,(c i).χ,(c i).primitive,(hd i).trans hK⟩

end
end AffineElliott
end
