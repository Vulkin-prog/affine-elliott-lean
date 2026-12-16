module

public import AffineElliott.MalcevWords
public import AffineElliott.MarkedClass

/-! # The weighted law for the same Mal'cev coordinates -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LimitLaw
open MeasureTheory ErdosGRH
open Chowla (Signal)
open Chowla.Direct (NativeWord)
variable {j : ℕ} {q ε : ℝ} {M : (ℤ → ℂ) → Prop}

theorem marked_subclass (hGRH : DirichletLNonvanishingRightOfHalf)
    (hj : 1 ≤ j) (hq : 0 ≤ q) (hε : 0 < ε) (hm : ∀ w, M w → NativeWord j q w) :
    ∀ᶠ P : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsFiniteMeasure μ] {T : Slice Ω} {X : ℕ → ℝ} {s : ℕ → Signal} {d : ℕ → ℕ → ℂ},
      ArrayControl X s → (∀ i n, 0 < n → ‖d i n‖ = 1) →
      IsLimit μ T X s d → 2*T.hi ≤ 5*T.lo →
      Integrable (markedClass M T P) μ ∧ |∫ y, markedClass M T P y ∂μ| < ε := by
  filter_upwards [eventually_gt_atTop 0,Chowla.Sieve.eventually_prime_count,
    marked_law hGRH hj hq hε] with P hP hp ha
  intro Ω _ μ _ T X s d hs hd ht hl
  have he := prime_estimates ht hs.1 hl (band_nonempty hP hp) hp
  have hi := markedClass_integrable hm he hP
  refine ⟨hi,?_⟩
  have h₁ : Integrable (fun y => sSup (correlations T P j q y)) μ := by
    simp_rw [normalized T hP]
    exact (he.int j q).div_const _
  rw [abs_of_nonneg (integral_nonneg fun y => (markedClass_bounds hm T P y).1)]
  exact (integral_mono hi h₁ (fun y => (markedClass_bounds hm T P y).2)).trans_lt
    (lt_of_le_of_lt (le_abs_self _) (ha hs hd ht hl))

/-- Lemma 11.3 for the entire Mal'cev class, with integrability of the
maximal function and uniformity over the limit laws. -/
theorem marked_malcev (hGRH : DirichletLNonvanishingRightOfHalf)
    (k m : ℕ) {B : ℝ} (hB : exp 1 ≤ B) (hε : 0 < ε) :
    ∀ᶠ P : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsFiniteMeasure μ] {T : Slice Ω} {X : ℕ → ℝ} {s : ℕ → Signal} {d : ℕ → ℕ → ℂ},
      ArrayControl X s → (∀ i n, 0 < n → ‖d i n‖ = 1) →
      IsLimit μ T X s d → 2*T.hi ≤ 5*T.lo →
      Integrable (markedClass (Malcev.Word k m B) T P) μ ∧
        |∫ y, markedClass (Malcev.Word k m B) T P y ∂μ| < ε := by
  obtain ⟨j,hj,q,hq,hw⟩ := Malcev.uniform_word k m hB
  exact marked_subclass hGRH hj hq hε hw

end LimitLaw

end
end AffineElliott
end
