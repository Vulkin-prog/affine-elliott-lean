module

public import AffineElliott.ProfileTransfer

/-! # The local Gowers profile with and without supplied candidates -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M d : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ} {H : ℕ → ℕ}
    {s : ℕ → Fin k → GeneralSite} {c : ℕ → Fin k → Candidate}
    {w : ℕ → ℕ → ℂ} {α A : ℝ}

theorem enlarge_box (hX : Tendsto X atTop atTop) {ε : ℝ}
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A ε) :
    ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) (max 1 A) ε := by
  filter_upwards [hc,hX.eventually_ge_atTop 1,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1]
    with i hi hx hl j
  exact ⟨(hi j).1.mono hx hl (le_max_right _ _),(hi j).2⟩

def gowersPrediction (d : ℕ) (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (Y α : ℝ)
    (s : Fin k → GeneralSite) (w : ℕ → ℂ) (r : Option (Fin k → Candidate)) :=
  (cubeTest a b d).chosen (haarMoment d a b M) Y α s w r

theorem gowersPrediction_none (Y α : ℝ) (s : Fin k → GeneralSite) (w : ℕ → ℂ) (u m : ℕ) :
    gowersPrediction d a b M Y α s w none u m = 0 := rfl

theorem gowersPrediction_some (Y α : ℝ) (s : Fin k → GeneralSite) (w : ℕ → ℂ)
    (c : Fin k → Candidate) (u m : ℕ) :
    gowersPrediction d a b M Y α s w (some c) u m =
      ‖ampProduct Y α s c‖^(2^(d+1)) * haarMoment d a b M (splitScale Y α) s c w *
        logMoment d a b (heights c) u m := rfl

/-- The profile limit of Theorem 7.2 for any fixed exponent A, with
all candidates supplied. There is no large-norm hypothesis. -/
theorem profile_supplied (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A (fitCost α/4))
    (C : ℝ) (d : ℕ) :
    Tendsto (fun i => maxTotal (X i) (H i) C (fun u m =>
      |blockGowers (d+1) (markedRow a b (s i) (w i)) u m ^ (2^(d+1)) -
        ‖ampProduct (X i) α (s i) (c i)‖^(2^(d+1)) *
          haarMoment d a b M (splitScale (X i) α) (s i) (c i) (w i) *
          logMoment d a b (heights (c i)) u m|) / X i) atTop (𝓝 0) := by
  exact LocalSmall.limit hX ((cube_hasHaar hGRH ha hM d).supplied hGRH ha hM hα hu
    (le_max_left 1 A) hX hH hw hs (enlarge_box hX hc) C)

/-- At each index take any vector of candidates in the enlarged
standard box, or none if at least one site has no candidate. -/
theorem profile_limit (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hh : ∀ᶠ i in atTop, H i ≤ (closedDyad (X i)).card)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    {r : ℕ → Option (Fin k → Candidate)} (hr : ∀ᶠ i in atTop, SearchResult (s i) (X i) α d (r i))
    (C : ℝ) :
    Tendsto (fun i => maxTotal (X i) (H i) C (fun u m =>
      |blockGowers (d+1) (markedRow a b (s i) (w i)) u m ^ (2^(d+1)) -
        gowersPrediction d a b M (X i) α (s i) (w i) (r i) u m|) / X i) atTop (𝓝 0) := by
  exact LocalSmall.limit hX ((cube_hasHaar hGRH ha hM d).profile hGRH ha hM hα hu
    hX hH hh hw hs hr C)

end
end AffineElliott
end
