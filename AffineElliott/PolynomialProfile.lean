module

public import AffineElliott.GowersProfile
public import AffineElliott.RationalHaar

/-! # The local polynomial profile with and without supplied candidates -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M d : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ} {H : ℕ → ℕ}
    {s : ℕ → Fin k → GeneralSite} {c : ℕ → Fin k → Candidate}
    {w : ℕ → ℕ → ℂ} {α A : ℝ}

def polynomialPrediction (d : ℕ) (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (Y α : ℝ)
    (s : Fin k → GeneralSite) (w : ℕ → ℂ) (r : Option (Fin k → Candidate)) :=
  (polynomialTest a b d).chosen (haarMax d a b M) Y α s w r

theorem polynomialPrediction_none (Y α : ℝ) (s : Fin k → GeneralSite) (w : ℕ → ℂ) (u m : ℕ) :
    polynomialPrediction d a b M Y α s w none u m = 0 := rfl

theorem polynomialPrediction_some (Y α : ℝ) (s : Fin k → GeneralSite) (w : ℕ → ℂ)
    (c : Fin k → Candidate) (u m : ℕ) :
    polynomialPrediction d a b M Y α s w (some c) u m =
      ‖ampProduct Y α s c‖ * haarMax d a b M (splitScale Y α) s c w *
        logMax d a b (heights c) u m := by
  simp [polynomialPrediction,polynomialTest,BlockTest.chosen,BlockTest.prediction,BlockTest.coefficient]

/-- The profile limit of Corollary 7.4 for any fixed exponent A, with
all candidates supplied. There is no large-norm hypothesis. -/
theorem polynomial_supplied (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A (fitCost α/4))
    (C : ℝ) (d : ℕ) :
    Tendsto (fun i => maxTotal (X i) (H i) C (fun u m =>
      |blockMax d (markedRow a b (s i) (w i)) u m -
        ‖ampProduct (X i) α (s i) (c i)‖ *
          haarMax d a b M (splitScale (X i) α) (s i) (c i) (w i) *
          logMax d a b (heights (c i)) u m|) / X i) atTop (𝓝 0) := by
  have h := LocalSmall.limit hX ((polynomial_hasHaar hGRH ha hM d).supplied hGRH ha hM hα hu
    (le_max_left 1 A) hX hH hw hs (enlarge_box hX hc) C)
  unfold BlockTest.error at h
  simpa only [polynomialTest,BlockTest.coefficient,pow_one] using h

/-- At each index take any vector of candidates in the enlarged
standard box, or none if at least one site has no candidate. -/
theorem polynomial_profile (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hh : ∀ᶠ i in atTop, H i ≤ (closedDyad (X i)).card)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    {r : ℕ → Option (Fin k → Candidate)} (hr : ∀ᶠ i in atTop, SearchResult (s i) (X i) α d (r i))
    (C : ℝ) :
    Tendsto (fun i => maxTotal (X i) (H i) C (fun u m =>
      |blockMax d (markedRow a b (s i) (w i)) u m -
        polynomialPrediction d a b M (X i) α (s i) (w i) (r i) u m|) / X i) atTop (𝓝 0) := by
  exact LocalSmall.limit hX ((polynomial_hasHaar hGRH ha hM d).profile hGRH ha hM hα hu
    hX hH hh hw hs hr C)

end
end AffineElliott
end
