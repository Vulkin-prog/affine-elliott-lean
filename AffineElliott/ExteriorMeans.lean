module

public import AffineElliott.ConditionalProducts

/-! # Exterior means and their common factor in Lemma 11.1 -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LimitLaw
open MeasureTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {T : Slice Ω} {A B : Set ℚ} {U V : Set Ω} {q : ℚ} {k : ℕ}
  {j : Fin k → ℚ} {c : Fin k → Bool} {f : Ω → ℂ}
open ErdosGRH
open Chowla (Signal)
variable {X : ℕ → ℝ} {s : ℕ → Signal} {d : ℕ → ℕ → ℂ}

@[instance_reducible] def factor (T : Slice Ω) (M : ℚ → Ω → ℂ) :=
  field T ∅ ⊔ ⨆ i, MeasurableSpace.comap (M i) inferInstance

theorem factor_zero (T : Slice Ω) : factor T 0 = field T ∅ := by
  change field T ∅ ⊔ (⨆ _ : ℚ, MeasurableSpace.comap (fun _ : Ω => (0:ℂ)) inferInstance) = _
  simp [MeasurableSpace.comap_const]

/-- These are versions of the means, so their measurability outside
all sets is simultaneous. The empty product is included. -/
def Exterior (μ : Measure Ω) (T : Slice Ω) (M : ℚ → Ω → ℂ) :=
  (∀ i, μ[T.letter i | field T {i}ᶜ] =ᵐ[μ] M i) ∧
  (∀ i (E : Set ℚ), Measurable[field T Eᶜ] (M i)) ∧
  (∀ i, μ[T.letter i | factor T M] =ᵐ[μ] M i) ∧
  ∀ {k : ℕ} (j : Fin k → ℚ), Function.Injective j → ∀ c : Fin k → Bool,
    μ[product T j c | factor T M] =ᵐ[μ] fun y => monomial j c (fun i => M i y)

variable [IsFiniteMeasure μ]

theorem Centered.exterior (h : Centered μ T) : Exterior μ T 0 := by
  unfold Exterior
  rw [factor_zero]
  refine ⟨fun i => conditional_zero (coord_int T _) (h i),fun _ _ => measurable_const,?_,?_⟩
  · intro i
    exact conditional_zero (coord_int T _) (fun U hu => h i U
      (field_mono T (Set.empty_subset _) _ hu))
  · rintro (_|k) j hj c
    · have he : product T j c = fun _ => (1:ℂ) := funext (fun _ => by simp [product,monomial])
      rw [he,condExp_const (field_le T ∅)]
      simp [monomial]
    · refine (h.distinct hj c).trans (Eventually.of_forall fun y => ?_)
      exact (prod_eq_zero (mem_univ (0 : Fin (k+1))) (by simp [turn])).symm

/-- The vanishing of the exterior means gives a single version on the
whole slice, measurable even with all the letters removed. -/
theorem exterior_means (hGRH : DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X s) (hd : ∀ i n, 0 < n → ‖d i n‖ = 1)
    (h : IsLimit μ T X s d) : Exterior μ T 0 := by
  exact (centered hGRH hs hd h).exterior

end LimitLaw

end
end AffineElliott
end
