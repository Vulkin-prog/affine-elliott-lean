module

public import AffineElliott.PrimeSums
public import AffineElliott.WeakInverse
public import AffineElliott.Subtraction
public import AffineElliott.Replacement
public import AffineElliott.FiniteMean
public import AffineElliott.AllConductors
public import AffineElliott.Corrections
public import AffineElliott.LargeModel
public import AffineElliott.PhaseInverse
public import AffineElliott.Inverse
public import AffineElliott.GeneralFits
public import AffineElliott.GeneralReplacement
public import AffineElliott.FormulaCells
public import AffineElliott.AsymptoticFormula
public import AffineElliott.LiouvilleDistance
public import AffineElliott.SignTwist
public import AffineElliott.SlowClasses
public import AffineElliott.Separate
public import AffineElliott.JointBillingsley
public import AffineElliott.PrimeSelections
public import AffineElliott.FourSigns
public import AffineElliott.FourWindows
public import AffineElliott.PrimeOrder
public import AffineElliott.LocalElliott
public import AffineElliott.LocalObservations
public import AffineElliott.LocalReplacement
public import AffineElliott.LocalProfile
public import AffineElliott.LocalHeights
public import AffineElliott.GlobalGowers
public import AffineElliott.GowersInverse
public import AffineElliott.PolynomialInverse
public import AffineElliott.GowersProfile
public import AffineElliott.Sharpness
public import AffineElliott.PolynomialProfile
public import AffineElliott.Neighbors
public import AffineElliott.FastCapture
public import AffineElliott.FreeInverse
public import AffineElliott.FreeModel
public import AffineElliott.FreeFormula
public import AffineElliott.FreeDetection
public import AffineElliott.FreePolynomial
public import AffineElliott.ClassInverse
public import AffineElliott.ParallelClasses
public import AffineElliott.MultiObservation
public import AffineElliott.MultiFormula
public import AffineElliott.BoxDetection
public import AffineElliott.LocalArray
public import AffineElliott.ExteriorMeans
public import AffineElliott.Recovery
public import AffineElliott.MarkedLaw
public import AffineElliott.TerminalDyad
public import AffineElliott.PowerRanges
public import AffineElliott.ZeroStep
public import AffineElliott.PowerPeak
public import AffineElliott.PowerTorus
public import AffineElliott.Stretched
public import AffineElliott.AsymptoticElliott
public import AffineElliott.CorrectedElliott
public import AffineGRH.New.Main

/-! # Affine correlations with the Dirichlet nonvanishing theorem discharged -/
public section

theorem AffineElliott.nonvanishing : ErdosGRH.DirichletLNonvanishingRightOfHalf :=
  New.grh

/-- The prime sum with the zero hypothesis discharged. -/
theorem AffineElliott.prime_sums_unconditional : AffineElliott.PrimeSumsStatement :=
  AffineElliott.prime_sums_input AffineElliott.nonvanishing

open Finset Filter
open scoped Classical Topology ComplexConjugate
open Chowla (Signal)
namespace AffineElliott

variable {X : ℕ → ℝ} {s : ℕ → Signal} {M : ℕ} {u v : ℝ}

/-- Proposition 2.1 with no zero hypothesis. -/
theorem one_array_unconditional
    (hs : ArrayControl X s) {m : ℕ} (hm : 0 < m) {h : Fin m → ℤ}
    (hh : Function.Injective h) (C : Finset (Fin m))
    (hM : 0 < M) (a : ℕ) (hu : 0 ≤ u) (hv : u < v) :
    Tendsto (fun i => (∑ n ∈ Ioc ⌊u*X i⌋₊ ⌊v*X i⌋₊ with n % M = a,
      ∏ j : Fin m, if j ∈ C then conj ((s i).value (translateN (h j) n))
        else (s i).value (translateN (h j) n)) / (X i:ℂ)) atTop (𝓝 0) :=
  one_array nonvanishing hs hm hh C hM a hu hv

variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ ε : ℝ}

/-- Simultaneous first fits without any zero hypothesis. -/
theorem weak_phase_inverse_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ X : ℝ in atTop, ∀ s : PhaseInstance a b M α δ X,
      ∀ j, HasFit (s.site j).f X (s.site j).cutoff A ε :=
  weak_phase_inverse nonvanishing ha hM hα hδ hε

end AffineElliott

section
-- subtraction_estimate_unconditional
namespace AffineElliott
open Real
variable {α D A : ℝ}

theorem subtraction_estimate_unconditional
    (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D) (hA : 1 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : PhaseSite) (c : Candidate), s.admissible X α →
    c.fits s X D (fitCost α) →
    ∀ (b : ℕ) [NeZero b], (b:ℝ) ≤ (log X)^A → ∀ ψ : DirichletCharacter ℂ b,
    ∀ t : ℝ, |t| ≤ X^A → ∀ x : ℝ, 0 < x → |log x-log X| ≤ A*(log (log X))^2 →
    ‖tested ψ t x (s.residual X (splitScale X α) c.H)‖ ≤ 43000*x/(log X)^(subtractRate α) :=
  subtraction_estimate nonvanishing hα hu hD hA
end AffineElliott
end

section
-- phase_replacement_uniform_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α D δ : ℝ}

theorem phase_replacement_uniform_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ (s : Fin k → PhaseSite) (c : Fin k → Candidate),
    (∀ j, (s j).admissible x α) → (∀ j, (c j).fits (s j) x D (fitCost α)) →
    ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale x I →
    ‖joint a b (fun j => (s j).value) w I - modelJoint a b x α s c w I‖ ≤ δ*x :=
  phase_replacement_uniform nonvanishing ha hM hα hu hD hδ
end AffineElliott
end

section
-- conductor_bound_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {δ : ℝ}

theorem conductor_bound_unconditional
    (ha : Forms a b) (hM : 0 < M) (hδ : 0 < δ) (d : ℕ) :
    ∃ T : ℕ, ∀ (q Q : ℕ), 0 < q → q ≤ Q → Q ≤ q^d →
    ∀ w : ℕ → ℂ, Weight M w → ∀ F : Fin k → ℕ → ℂ, (∀ i, BasedOn Q (F i)) →
    ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ j, CharacterAway Q χ (F j) →
    δ ≤ ‖finiteMean a b M Q w F‖ → q ≤ T :=
  conductor_bound nonvanishing ha hM hδ d
end AffineElliott
end

section
-- all_conductors_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {δ : ℝ}

theorem all_conductors_unconditional
    (ha : Forms a b) (hM : 0 < M) (hδ : 0 < δ) :
    ∃ T : ℕ, 0 < T ∧ ∀ q : Fin k → ℕ, (∀ i, 0 < q i) →
    LocalLower a b M δ q → ∀ i, q i ∣ T ∧ q i ≤ T :=
  all_conductors nonvanishing ha hM hδ
end AffineElliott
end

section
-- model_corrections_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ : ℝ}

theorem model_corrections_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ (s : Fin k → PhaseSite) (c : Fin k → Candidate) (w : ℕ → ℂ), Weight M w →
    (∀ i, (s i).admissible X α) →
    δ ≤ ‖arithmeticMean a b M s c w (splitScale X α)‖ →
    (∀ i, δ ≤ ‖(s i).amplitude X (splitScale X α) (c i).H‖) →
    ∀ i, ((c i).q:ℝ) ≤ C ∧ ∃ τ : ℝ, |τ| < 400 ∧
      distSq (s i).f (twist (c i).χ ((c i).t+τ)) (s i).cutoff ≤ C :=
  model_corrections nonvanishing ha hM hα hδ
end AffineElliott
end

section
-- large_model_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ : ℝ}

theorem large_model_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hδ : 0 < δ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ X : ℝ in atTop, ∀ r : PhaseInstance a b M α δ X,
      ∃ c : Fin k → Candidate, (∀ i, (c i).fits (r.site i) X D (fitCost α)) ∧
      δ/2*X ≤ ‖rawModel a b r.site c (splitScale X α) r.w r.I‖ ∧
      ∀ i, δ/4 ≤ ‖(r.site i).amplitude X (splitScale X α) (c i).H‖ :=
  large_model nonvanishing ha hM hα hu hδ
end AffineElliott
end

section
-- phase_formula_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α D δ : ℝ}

theorem phase_formula_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : Fin k → PhaseSite) (c : Fin k → Candidate),
      (∀ j, (s j).admissible X α) → (∀ j, (c j).fits (s j) X D (fitCost α)) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale X I →
      ‖joint a b (fun j => (s j).value) w I - phaseMain a b M X α s c w I‖ ≤ δ * X :=
  phase_formula nonvanishing ha hM hα hu hD hδ
end AffineElliott
end

section
-- phase_inverse_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α : ℝ}

theorem phase_inverse_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) :
    PhaseInverseAt a b M α :=
  phase_inverse nonvanishing ha hM hα hu
end AffineElliott
end

section
-- inverse_at_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α : ℝ}

theorem inverse_at_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) : InverseAt a b M α :=
  inverse_at nonvanishing ha hM hα hu
end AffineElliott
end

section
-- simultaneous_inverse_unconditional
namespace AffineElliott
open Real
theorem simultaneous_inverse_unconditional
    :
    SimultaneousInverse :=
  simultaneous_inverse nonvanishing
end AffineElliott
end

section
-- varying_functions_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}

theorem varying_functions_unconditional
    (ha : Forms a b) (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      ∀ᶠ X : ℝ in atTop, ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ),
        (∀ j, MultiplicativeDisk (f j)) → Weight M w →
        (∃ j, Far (f j) A (A*X^(k-1))) →
        ‖partialSum (entry a b f w) ⌊X⌋₊‖ ≤ η*X :=
  varying_functions nonvanishing ha hM hη
end AffineElliott
end

section
-- elliott_ordinary_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}

theorem elliott_ordinary_unconditional
    (ha : Forms a b) (hM : 0 < M)
    {j : Fin k} {g : ℕ → ℂ} (hs : Strong g)
    (f : ℝ → Fin k → ℕ → ℂ) (w : ℝ → ℕ → ℂ)
    (hf : ∀ X, ∀ i, MultiplicativeDisk (f X i)) (hw : ∀ X, Weight M (w X))
    (he : ∀ X, f X j = g) :
    Tendsto (fun X : ℝ => partialSum (entry a b (f X) (w X)) ⌊X⌋₊ / (X:ℂ)) atTop (𝓝 0) :=
  elliott_ordinary nonvanishing ha hM hs f w hf hw he
end AffineElliott
end

section
-- elliott_log_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}

theorem elliott_log_unconditional
    (ha : Forms a b) (hM : 0 < M)
    {j : Fin k} {g : ℕ → ℂ} (hs : Strong g)
    {ι : Type} {l : Filter ι} {U V : ι → ℝ} (huv : ∀ᶠ i in l, U i ≤ V i)
    (hm : Tendsto (fun i => mass ⌊U i⌋₊ ⌊V i⌋₊) l atTop)
    (f : ι → Fin k → ℕ → ℂ) (w : ι → ℕ → ℂ)
    (hf : ∀ i j, MultiplicativeDisk (f i j)) (hw : ∀ i, Weight M (w i))
    (hj : ∀ i, f i j = g) :
    Tendsto (fun i => logMean (entry a b (f i) (w i)) (U i) (V i)) l (𝓝 0) :=
  elliott_log nonvanishing ha hM hs huv hm f w hf hw hj
end AffineElliott
end

section
-- missing_candidate_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ : ℝ}

theorem missing_candidate_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ s : Fin k → GeneralSite, (∀ j, (s j).admissible X α) →
      (∃ j, ¬ ∃ c : Candidate, c.standard (s j) k X α) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale X I →
      ‖joint a b (fun j => (s j).value) w I‖ < δ * X :=
  missing_candidate nonvanishing ha hM hα hu hδ
end AffineElliott
end

section
-- general_replacement_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α D ε δ : ℝ}

theorem general_replacement_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    (he : 2*ε < fitCost α) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : Fin k → GeneralSite) (c : Fin k → Candidate),
      (∀ j, (s j).admissible X α) → (∀ j, (c j).matchesSite (s j) X D ε) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale X I →
      ‖joint a b (fun j => (s j).value) w I -
        joint a b (fun j => (s j).approx X (splitScale X α) (c j).H) w I‖ ≤ δ * X :=
  general_replacement nonvanishing ha hM hα hu hD he hδ
end AffineElliott
end

section
-- cell_formula_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α D ε δ : ℝ}

theorem cell_formula_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    (he : 2*ε < fitCost α) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : Fin k → GeneralSite) (c : Fin k → Candidate),
      (∀ j, (s j).admissible X α) → (∀ j, (c j).matchesSite (s j) X D ε) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale X I →
      ‖joint a b (fun j => (s j).value) w I -
        generalFactor a b M X α s c w * cellIntegral (logPhase a b (fun j => (c j).t)) I‖ ≤
          δ * X :=
  cell_formula nonvanishing ha hM hα hu hD he hδ
end AffineElliott
end

section
-- asymptotic_formula_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α D ε δ : ℝ}

theorem asymptotic_formula_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    (he : 2*ε < fitCost α) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : Fin k → GeneralSite) (c : Fin k → Candidate),
      (∀ j, (s j).admissible X α) → (∀ j, (c j).matchesSite (s j) X D ε) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ u v : ℝ, X ≤ u → u ≤ v → v ≤ 2*X →
      ∀ I : Finset ℕ, IntervalPoints u v I →
      ‖joint a b (fun j => (s j).value) w I / (X:ℂ) -
        generalFactor a b M X α s c w *
        ((∫ x in u..v, wave (logPhase a b (fun j => (c j).t)) x) / (X:ℂ))‖ ≤ δ :=
  asymptotic_formula nonvanishing ha hM hα hu hD he hδ
end AffineElliott
end

section
-- standard_formula_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ : ℝ}

theorem standard_formula_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : Fin k → GeneralSite) (c : Fin k → Candidate),
      (∀ j, (s j).admissible X α) → (∀ j, (c j).standard (s j) k X α) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ u v : ℝ, X ≤ u → u ≤ v → v ≤ 2*X →
      ∀ I : Finset ℕ, IntervalPoints u v I →
      ‖joint a b (fun j => (s j).value) w I / (X:ℂ) -
        generalFactor a b M X α s c w *
        ((∫ x in u..v, wave (logPhase a b (fun j => (c j).t)) x) / (X:ℂ))‖ ≤ δ :=
  standard_formula nonvanishing ha hM hα hu hδ
end AffineElliott
end

section
-- liouville_distance_unconditional
namespace AffineElliott
open Real
variable {A α δ : ℝ}

theorem liouville_distance_unconditional
    (hA : 0 ≤ A) (hα : 0 < α) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, exp ((log X)^α) ≤ y → y ≤ X →
    ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X^A → ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
      |t| ≤ X^A → (α-δ)*log (log X) ≤ distSq liou (twist χ t) y :=
  liouville_distance nonvanishing hA hα hδ
end AffineElliott
end

section
-- liouville_strong_unconditional
namespace AffineElliott
open Real
theorem liouville_strong_unconditional
    : Strong liou :=
  liouville_strong nonvanishing
end AffineElliott
end

section
-- slow_progression_unconditional
namespace AffineElliott
open Real
variable {X : ℕ → ℝ} {s : ℕ → PhaseSite} {e : Bool} {r : ℝ} {q a : ℕ}

theorem slow_progression_unconditional
    (hX : Tendsto X atTop atTop) (hy : Tendsto (fun i => (s i).cutoff) atTop atTop)
    (hu : ∀ᶠ i in atTop, (s i).cutoff ≤ X i) (hf : ∀ i, (s i).f = parityPhase e)
    (ha : a < q) (hr : 0 < r) :
    negligible X (fun i => classSum (s i).value (r*X i) q a -
      ((r*X i:ℝ):ℂ)/q * (s i).parityMean e (X i)) :=
  slow_progression nonvanishing hX hy hu hf ha hr
end AffineElliott
end

section
-- separate_observations_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ : ℝ}

theorem separate_observations_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ j : Fin k, ∀ X : ℝ, Y ≤ X → ∀ y : Fin k → ℝ, Y ≤ y j →
      (∀ l, l ≠ j → exp ((log X)^α) ≤ y l) → (∀ l, y l ≤ X) →
      ∀ (A : Fin k → Observation) (w : ℕ → ℂ), Weight M w →
      ∀ u v : ℝ, X ≤ u → u ≤ v → v ≤ 2*X → ∀ I : Finset ℕ, IntervalPoints u v I →
      ‖joint a b (fun l => (A l).value (y l)) w I / (X:ℂ) -
        ((v-u:ℝ):ℂ) / X * cycle M w * (∏ l, (A l).mean X (y l))‖ ≤ δ :=
  separate_observations nonvanishing ha hM hα hu hδ
end AffineElliott
end

section
-- poisson_dirichlet_residue_unconditional
namespace AffineElliott
open Real
variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {M r : ℕ} {I : ℝ → Finset ℕ}

theorem poisson_dirichlet_residue_unconditional
    (ha : Forms a b)
    (hr : r < M) (hi : FullIntervals I) :
    Tendsto (fun X => systemLaw a b (dyadClass (I X) M r)) atTop (𝓝 (jointPD k)) :=
  poisson_dirichlet_residue nonvanishing ha hr hi
end AffineElliott
end

section
-- poisson_dirichlet_unconditional
namespace AffineElliott
open Real
variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}

theorem poisson_dirichlet_unconditional
    (ha : Forms a b) :
    Tendsto (fun X => systemLaw a b (closedDyad X)) atTop (𝓝 (jointPD k)) :=
  poisson_dirichlet nonvanishing ha
end AffineElliott
end

section
-- selection_density_unconditional
namespace AffineElliott
open Real
variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {M r : ℕ} {I : ℝ → Finset ℕ}

theorem selection_density_unconditional
    (ha : Forms a b)
    (hr : r < M) (hi : FullIntervals I) (θ : Fin k → ℝ) (σ : Fin k → Bool) :
    Tendsto (fun X => (((dyadClass (I X) M r).filter (primeSelection a b θ σ)).card:ℝ) /
      (dyadClass (I X) M r).card) atTop (𝓝 ((∏ j, largeProbability (θ j)) / 2^k)) :=
  selection_density nonvanishing ha hr hi θ σ
end AffineElliott
end

section
-- four_signs_unconditional
namespace AffineElliott
open Real
theorem four_signs_unconditional
    {I : ℝ → Finset ℕ} (hi : FullIntervals I) {θ : Fin 3 → ℝ}
    (hθ : ∀ i, 0 < θ i) (σ : Fin 4 → Bool) :
    Tendsto (fun X => (((I X).filter (fourSelection θ σ)).card:ℝ) / (I X).card)
      atTop (𝓝 ((∏ i, (1-dickman (1/θ i))) / 16)) :=
  four_signs nonvanishing hi hθ σ
end AffineElliott
end

section
-- four_square_root_unconditional
namespace AffineElliott
open Real
theorem four_square_root_unconditional
    {I : ℝ → Finset ℕ} (hi : FullIntervals I) (σ : Fin 4 → Bool) :
    Tendsto (fun X => (((I X).filter (fourSelection (fun _ => 1/2) σ)).card:ℝ) / (I X).card)
      atTop (𝓝 ((log 2)^3 / 16)) :=
  four_square_root nonvanishing hi σ
end AffineElliott
end

section
-- four_prefix_unconditional
namespace AffineElliott
open Real
theorem four_prefix_unconditional
    {θ : Fin 3 → ℝ} (hθ : ∀ i, 0 < θ i) (σ : Fin 4 → Bool) :
    Tendsto (fun X : ℝ => eventFrequency (fourSelection θ σ) (Icc 1 ⌊X⌋₊)) atTop
      (𝓝 ((∏ i, (1-dickman (1/θ i))) / 16)) :=
  four_prefix nonvanishing hθ σ
end AffineElliott
end

section
-- four_harmonic_unconditional
namespace AffineElliott
open Real
theorem four_harmonic_unconditional
    {θ : Fin 3 → ℝ} (hθ : ∀ i, 0 < θ i) (σ : Fin 4 → Bool)
    {ι : Type} {l : Filter ι} {U V : ι → ℝ} (huv : ∀ᶠ i in l, U i ≤ V i)
    (hm : Tendsto (fun i => mass ⌊U i⌋₊ ⌊V i⌋₊) l atTop) :
    Tendsto (fun i => harmonicFrequency (fourSelection θ σ) (U i) (V i))
      l (𝓝 ((∏ i, (1-dickman (1/θ i))) / 16)) :=
  four_harmonic nonvanishing hθ σ huv hm
end AffineElliott
end

section
-- prime_ordering_unconditional
namespace AffineElliott
open Real
variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {M r : ℕ} {I : ℝ → Finset ℕ}

theorem prime_ordering_unconditional
    (ha : Forms a b)
    (hr : r < M) (hi : FullIntervals I) (σ : Equiv.Perm (Fin k)) :
    Tendsto (fun X => eventFrequency (primeOrdering a b σ) (dyadClass (I X) M r)) atTop
      (𝓝 (1/k.factorial : ℝ)) :=
  prime_ordering nonvanishing ha hr hi σ
end AffineElliott
end

section
-- prime_cdf_unconditional
namespace AffineElliott
open Real
variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {M r : ℕ} {I : ℝ → Finset ℕ}

theorem prime_cdf_unconditional
    (ha : Forms a b)
    (hr : r < M) (hi : FullIntervals I) (j : Fin k) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun X => eventFrequency (fun n =>
      let m := lin (a j) (b j) n
      log (plusPrime m) / log m ≤ θ) (dyadClass (I X) M r)) atTop (𝓝 (dickman (1/θ))) :=
  prime_cdf nonvanishing ha hr hi j hθ
end AffineElliott
end

section
-- local_elliott_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ} {w : ℕ → ℕ → ℂ} {j : Fin k} {g : ℕ → ℂ} {f : ℕ → Fin k → ℕ → ℂ}

theorem local_elliott_unconditional
    (ha : Forms a b)
    (hM : 0 < M) (hX : Tendsto X atTop atTop) (hs : Strong g)
    (hf : ∀ i l, MultiplicativeDisk (f i l)) (hw : ∀ i, Weight M (w i))
    (hj : ∀ i, f i j = g) {H : ℕ → ℕ} (hH : Tendsto H atTop atTop)
    (C : ℝ) (W : WordFamily) (d : ℕ) :
    Tendsto (fun i => maxTotal (X i) (H i) C (localTest W (d+1) (entry a b (f i) (w i))) / X i)
      atTop (𝓝 0) :=
  local_elliott nonvanishing ha hM hX hs hf hw hj hH C W d
end AffineElliott
end

section
-- local_observations_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ} {w : ℕ → ℕ → ℂ} {α : ℝ} {y : ℕ → Fin k → ℝ}

theorem local_observations_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i))
    (hy : ∀ᶠ i in atTop, ∀ j, exp ((log (X i))^α) ≤ y i j ∧ y i j ≤ X i)
    (A : ℕ → Fin k → Observation) {H : ℕ → ℕ} (hH : Tendsto H atTop atTop)
    (C : ℝ) (W : WordFamily) (d : ℕ) :
    Tendsto (fun i => maxTotal (X i) (H i) C
       (localTest W (d+1) (observationError a b (X i) (A i) (y i) (w i))) / X i)
      atTop (𝓝 0) :=
  local_observations nonvanishing ha hM hα hu hX hw hy A hH C W d
end AffineElliott
end

section
-- local_replacement_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ} {w : ℕ → ℕ → ℂ} {α A ε : ℝ} {s : ℕ → Fin k → GeneralSite} {c : ℕ → Fin k → Candidate}

theorem local_replacement_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hA : 1 ≤ A) (he : 2*ε < fitCost α)
    (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i))
    (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A ε)
    {H : ℕ → ℕ} (hH : Tendsto H atTop atTop) (C : ℝ) (W : WordFamily) (d : ℕ) :
    Tendsto (fun i => maxTotal (X i) (H i) C
      (localTest W (d+1) (fun n => markedRow a b (s i) (w i) n -
        modelRow a b (X i) α (s i) (c i) (w i) n)) / X i) atTop (𝓝 0) :=
  local_replacement nonvanishing ha hM hα hu hA he hX hw hs hc hH C W d
end AffineElliott
end

section
-- local_periodic_reduction_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ} {W J H : ℕ → ℕ} {w : ℕ → ℕ → ℂ} {α A ε : ℝ} {s : ℕ → Fin k → GeneralSite} {c : ℕ → Fin k → Candidate}

theorem local_periodic_reduction_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hA : 1 ≤ A) (he : 2*ε < fitCost α) (hX : Tendsto X atTop atTop)
    (hW : Tendsto W atTop atTop) (hJ : Tendsto J atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A ε)
    (hz : ∀ᶠ i in atTop, W i ≤ splitScale (X i) α ∧ ∀ j, (c i j).q ≤ W i)
    (hH : Tendsto H atTop atTop) (C : ℝ) (d : ℕ) :
    UniformSmall X H C d (fun i n => markedRow a b (s i) (w i) n -
      capProfile a b (X i) α M (W i) (J i) (s i) (c i) (w i) n) :=
  local_periodic_reduction nonvanishing ha hM hα hu hA he hX hW hJ hw hs hc hz hH C d
end AffineElliott
end

section
-- local_inverse_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ : ℝ}

theorem local_inverse_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (C : ℝ) (d : ℕ) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Y : ℝ) (H : ℕ), K ≤ Y → K ≤ H → H ≤ (closedDyad Y).card →
      ∀ s : Fin k → GeneralSite, (∀ j, (s j).admissible Y α) →
      ∀ w : ℕ → ℂ, Weight M w →
        δ*Y ≤ maxTotal Y H C (blockGowers (d+1) (markedRow a b s w)) →
        ∃ c : Fin k → Candidate, LocalFit (beta a b) s c Y H (d+1) K :=
  local_inverse nonvanishing ha hM hα hu C d hδ
end AffineElliott
end

section
-- global_model_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ : ℝ}

theorem global_model_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (d : ℕ) (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ s : Fin k → GeneralSite, (∀ j, (s j).admissible Y α) →
      ∀ w : ℕ → ℂ, Weight M w →
      (∀ c : Fin k → Candidate, (∀ j, (c j).standard (s j) k Y α) →
        globalGowers (d+1) (fun n => markedRow a b s w n - modelRow a b Y α s c w n) Y ≤ δ) ∧
      ((∃ j, ¬∃ c : Candidate, c.standard (s j) k Y α) →
        globalGowers (d+1) (markedRow a b s w) Y ≤ δ) :=
  global_model nonvanishing ha hM hα hu d hδ
end AffineElliott
end

section
-- gowers_inverse_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ : ℝ}

theorem gowers_inverse_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (d : ℕ) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ Y : ℝ in atTop, ∀ s : Fin k → GeneralSite,
      (∀ j, (s j).admissible Y α) → ∀ w : ℕ → ℂ, Weight M w →
        δ ≤ globalGowers (d+1) (markedRow a b s w) Y →
        Simultaneous (beta a b) (fun j => (s j).f) (fun j => (s j).cutoff) Y K ∧
        Detected Y K (markedRow a b s w) :=
  gowers_inverse nonvanishing ha hM hα hu d hδ
end AffineElliott
end

section
-- polynomial_inverse_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ : ℝ}

theorem polynomial_inverse_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (d : ℕ) (hδ : 0 < δ) :
    ∃ q : ℕ, 0 < q ∧ ∃ K : ℝ, 1 ≤ K ∧ (q:ℝ) ≤ K ∧
    ∀ᶠ Y : ℝ in atTop, ∀ s : Fin k → GeneralSite, (∀ j, (s j).admissible Y α) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale Y I →
      ∀ p : Polynomial ℝ, p.natDegree ≤ d →
        δ*Y ≤ ‖∑ n ∈ I, polyTwist (markedRow a b s w) p n‖ →
        Simultaneous (beta a b) (fun j => (s j).f) (fun j => (s j).cutoff) Y K ∧
        Detected Y K (markedRow a b s w) ∧ RationalBox d q Y K p :=
  polynomial_inverse nonvanishing ha hM hα hu d hδ
end AffineElliott
end

section
-- profile_supplied_unconditional
namespace AffineElliott
open Real
variable {k M d : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ} {H : ℕ → ℕ}
    {s : ℕ → Fin k → GeneralSite} {c : ℕ → Fin k → Candidate}
    {w : ℕ → ℕ → ℂ} {α A : ℝ}

theorem profile_supplied_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A (fitCost α/4))
    (C : ℝ) (d : ℕ) :
    Tendsto (fun i => maxTotal (X i) (H i) C (fun u m =>
      |blockGowers (d+1) (markedRow a b (s i) (w i)) u m ^ (2^(d+1)) -
        ‖ampProduct (X i) α (s i) (c i)‖^(2^(d+1)) *
          haarMoment d a b M (splitScale (X i) α) (s i) (c i) (w i) *
          logMoment d a b (heights (c i)) u m|) / X i) atTop (𝓝 0) :=
  profile_supplied nonvanishing ha hM hα hu hX hH hw hs hc C d
end AffineElliott
end

section
-- profile_limit_unconditional
namespace AffineElliott
open Real
variable {k M d : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ} {H : ℕ → ℕ}
    {s : ℕ → Fin k → GeneralSite} {c : ℕ → Fin k → Candidate}
    {w : ℕ → ℕ → ℂ} {α A : ℝ}

theorem profile_limit_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hh : ∀ᶠ i in atTop, H i ≤ (closedDyad (X i)).card)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    {r : ℕ → Option (Fin k → Candidate)} (hr : ∀ᶠ i in atTop, SearchResult (s i) (X i) α d (r i))
    (C : ℝ) :
    Tendsto (fun i => maxTotal (X i) (H i) C (fun u m =>
      |blockGowers (d+1) (markedRow a b (s i) (w i)) u m ^ (2^(d+1)) -
        gowersPrediction d a b M (X i) α (s i) (w i) (r i) u m|) / X i) atTop (𝓝 0) :=
  profile_limit nonvanishing ha hM hα hu hX hH hh hw hs hr C
end AffineElliott
end

section
-- global_sharp_unconditional
namespace AffineElliott
open Real
variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}

theorem global_sharp_unconditional
    (ha : Forms a b) :
    ∃ η : ℝ, 0 < η ∧ ∀ B : ℝ, ∀ᶠ X : ℝ in atTop,
      let t := sharpTwists (beta a b) η (X^(k-1))
      (∀ j, (pureSites X t j).admissible X 1) ∧
      momentSize (beta a b) t X = η ∧ HeightObstruction X B k t ∧
      X/4 ≤ ‖∑ n ∈ closedDyad X, pureRow a b X t n‖ :=
  global_sharp nonvanishing ha
end AffineElliott
end

section
-- local_sharp_unconditional
namespace AffineElliott
open Real
variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}

theorem local_sharp_unconditional
    (ha : Forms a b) (d : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ B : ℝ, ∀ᶠ X : ℝ in atTop,
      ∀ H : ℕ, 0 < H → H ≤ dyadSize X →
      let t := sharpTwists (beta a b) η (localHeight k (d+1) X H)
      (∀ j, (pureSites X t j).admissible X 1) ∧
      localFrequency (beta a b) t X H (d+1) = η ∧
      HeightObstruction X B (k+d+1) t ∧
      (∀ u, Ico u (u+H) ⊆ closedDyad X →
        ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧
          (H:ℝ)/2 ≤ ‖∑ n ∈ Ico u (u+H), polyTwist (pureRow a b X t) p n‖) ∧
      ∀ C : ℝ, 0 ≤ C → X/12 ≤ maxTotal X H C (blockGowers (d+1) (pureRow a b X t)) :=
  local_sharp nonvanishing ha d
end AffineElliott
end

section
-- polynomial_supplied_unconditional
namespace AffineElliott
open Real
variable {k M d : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ} {H : ℕ → ℕ}
    {s : ℕ → Fin k → GeneralSite} {c : ℕ → Fin k → Candidate}
    {w : ℕ → ℕ → ℂ} {α A : ℝ}

theorem polynomial_supplied_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A (fitCost α/4))
    (C : ℝ) (d : ℕ) :
    Tendsto (fun i => maxTotal (X i) (H i) C (fun u m =>
      |blockMax d (markedRow a b (s i) (w i)) u m -
        ‖ampProduct (X i) α (s i) (c i)‖ *
          haarMax d a b M (splitScale (X i) α) (s i) (c i) (w i) *
          logMax d a b (heights (c i)) u m|) / X i) atTop (𝓝 0) :=
  polynomial_supplied nonvanishing ha hM hα hu hX hH hw hs hc C d
end AffineElliott
end

section
-- polynomial_profile_unconditional
namespace AffineElliott
open Real
variable {k M d : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ} {H : ℕ → ℕ}
    {s : ℕ → Fin k → GeneralSite} {c : ℕ → Fin k → Candidate}
    {w : ℕ → ℕ → ℂ} {α A : ℝ}

theorem polynomial_profile_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hh : ∀ᶠ i in atTop, H i ≤ (closedDyad (X i)).card)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    {r : ℕ → Option (Fin k → Candidate)} (hr : ∀ᶠ i in atTop, SearchResult (s i) (X i) α d (r i))
    (C : ℝ) :
    Tendsto (fun i => maxTotal (X i) (H i) C (fun u m =>
      |blockMax d (markedRow a b (s i) (w i)) u m -
        polynomialPrediction d a b M (X i) α (s i) (w i) (r i) u m|) / X i) atTop (𝓝 0) :=
  polynomial_profile nonvanishing ha hM hα hu hX hH hh hw hs hr C
end AffineElliott
end

section
-- local_neighbors_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ}
    {s : ℕ → Fin k → GeneralSite} {w : ℕ → ℕ → ℂ} {j : Fin k} {α : ℝ} {H : ℕ → ℕ}

theorem local_neighbors_unconditional
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hy : GrowingSites X s) (hw : ∀ i, Weight M (w i))
    (hs : ∀ᶠ i in atTop, (s i j).admissible (X i) α)
    (h : CentralStrong X (fun i => s i j)) (hH : Tendsto H atTop atTop)
    (C : ℝ) (W : WordFamily) (d : ℕ) :
    Tendsto (fun i => maxTotal (X i) (H i) C (localTest W (d+1)
      (markedRow a b (s i) (w i))) / X i) atTop (𝓝 0) :=
  local_neighbors nonvanishing ha hM hα hu hX hy hw hs h hH C W d
end AffineElliott
end

section
-- fixed_neighbors_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ}
    {s : ℕ → Fin k → GeneralSite} {w : ℕ → ℕ → ℂ} {j : Fin k} {α : ℝ} {H : ℕ → ℕ}

theorem fixed_neighbors_unconditional
    (ha : Forms a b) (hM : 0 < M) (hX : Tendsto X atTop atTop)
    (hy : GrowingSites X s) (hw : ∀ i, Weight M (w i))
    {g : ℕ → ℂ} (hg : Strong g) (hf : ∀ i, (s i j).f = g)
    {ρ : ℝ} (hρ : 0 < ρ) (hl : ∀ᶠ i in atTop, (X i)^ρ ≤ (s i j).cutoff)
    (hH : Tendsto H atTop atTop) (C : ℝ) (W : WordFamily) (d : ℕ) :
    Tendsto (fun i => maxTotal (X i) (H i) C (localTest W (d+1)
      (markedRow a b (s i) (w i))) / X i) atTop (𝓝 0) :=
  fixed_neighbors nonvanishing ha hM hX hy hw hg hf hρ hl hH C W d
end AffineElliott
end

section
-- fast_capture_unconditional
namespace AffineElliott
open Real
theorem fast_capture_unconditional
    {k M : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ} {α δ : ℝ}
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (d : ℕ) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ X : ℝ in atTop, ∀ s : Fin (k+1) → GeneralSite,
      B ≤ (s 0).cutoff → (∀ j : Fin k, (s j.succ).admissible X α) →
      ∀ w : ℕ → ℂ, Weight M w → δ ≤ globalGowers (d+1) (markedRow a b s w) X →
        Paired.Preliminary (beta a b) (fun j : Fin k => s j.succ) X B :=
  fast_capture nonvanishing ha hM hα hu d hδ
end AffineElliott
end

section
-- free_inverse_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ} {α K δ : ℝ}

theorem free_inverse_unconditional
    (ha : Forms a b) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (d : ℕ) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (x : ℝ) (s : Fin (k+1) → GeneralSite),
      FreeRange s x α B → ∀ w, Weight M w → δ ≤ globalGowers (d+1) (markedRow a b s w) x →
      ∃ c : Fin (k+1) → Candidate, SystemFit (beta a b) s c x B :=
  free_inverse (fun _ => nonvanishing) ha hM hα hu d hδ
end AffineElliott
end

section
-- free_replacement_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ} {α K δ : ℝ} {X : ℕ → ℝ} {s : ℕ → Fin (k+1) → GeneralSite}
    {w : ℕ → ℕ → ℂ} {e : ℕ → Fin (k+1) → Candidate}

theorem free_replacement_unconditional
    (ha : Forms a b) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (hK : 1 ≤ K) (hX : Tendsto X atTop atTop)
    (hs : FreeSites X s α) (hw : ∀ i, Weight M (w i))
    (ht : ∀ᶠ i in atTop, SystemFit (beta a b) (s i) (e i) (X i) K) (d : ℕ) :
    CubeSmall X d (fun i n => markedRow a b (s i) (w i) n -
      freeModel a b (X i) α (s i) (e i) (w i) n) :=
  free_replacement (fun _ => nonvanishing) ha hM hα hu hK hX hs hw ht d
end AffineElliott
end

section
-- free_formula_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ} {α K δ : ℝ}

theorem free_formula_unconditional
    (ha : Forms a b) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x : ℝ, ∀ s : Fin (k+1) → GeneralSite,
      FreeRange s x α R → ∀ c, SystemFit (beta a b) s c x K → ∀ w, Weight M w →
      ∀ u v : ℝ, x ≤ u → u ≤ v → v ≤ 2*x → ∀ I : Finset ℕ, IntervalPoints u v I →
      ‖joint a b (fun j => (s j).value) w I / (x:ℂ) -
        freeFactor a b M x α s c w *
        ((∫ y in u..v, wave (logPhase a b (fun j => (c j).t)) y) / (x:ℂ))‖ ≤ δ :=
  free_formula (fun _ => nonvanishing) ha hM hα hu hK hδ
end AffineElliott
end

section
-- free_gowers_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ} {α K δ : ℝ}

theorem free_gowers_unconditional
    (ha : Forms a b) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (d : ℕ) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (x : ℝ) (s : Fin (k+1) → GeneralSite),
      FreeRange s x α K → ∀ w, Weight M w → δ ≤ globalGowers (d+1) (markedRow a b s w) x →
      (∃ c : Fin (k+1) → Candidate, SystemFit (beta a b) s c x K) ∧
        Detected x K (markedRow a b s w) :=
  free_gowers (fun _ => nonvanishing) ha hM hα hu d hδ
end AffineElliott
end

section
-- free_polynomial_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ} {α K δ : ℝ}

theorem free_polynomial_unconditional
    (ha : Forms a b) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (d : ℕ) (hδ : 0 < δ) :
    ∃ q : ℕ, 0 < q ∧ ∃ K : ℝ, 1 ≤ K ∧ (q:ℝ) ≤ K ∧
    ∀ (Y : ℝ) (s : Fin (k+1) → GeneralSite), FreeRange s Y α K →
      ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale Y I →
      ∀ p : Polynomial ℝ, p.natDegree ≤ d →
        δ*Y ≤ ‖∑ n ∈ I, polyTwist (markedRow a b s w) p n‖ →
        Simultaneous (beta a b) (fun j => (s j).f) (fun j => (s j).cutoff) Y K ∧
        Detected Y K (markedRow a b s w) ∧ RationalBox d q Y K p :=
  free_polynomial (fun _ => nonvanishing) ha hM hα hu d hδ
end AffineElliott
end

section
-- class_inverse_unconditional
namespace AffineElliott
open Real Directions
variable {ι G : Type} [Fintype ι] [Fintype G] {K : Set (ι → ℝ)} {u : G → ι → ℤ}
    {L : G → Parallel} {M d : ℕ} {α B δ x : ℝ} {X : ℕ → ℝ}
    {S : ℕ → SiteData L} {E : ℕ → FitData L} {w : ℕ → (ι → ZMod M) → ℂ}

theorem class_inverse_unconditional
    (h : Geometry K u) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (d : ℕ) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x → ∀ s : SiteData L, Admissible L s x α B →
      ∀ w : (ι → ZMod M) → ℂ, (∀ r, ‖w r‖ ≤ 1) →
        δ ≤ regionNorm K (d+1) (productRow L u s w) x →
        ∃ e : FitData L, Fitted L s e x B :=
  class_inverse (fun _ _ => nonvanishing) h hM hα hu d hδ
end AffineElliott
end

section
-- class_replacement_unconditional
namespace AffineElliott
open Real Directions
variable {ι G : Type} [Fintype ι] [Fintype G] {K : Set (ι → ℝ)} {u : G → ι → ℤ}
    {L : G → Parallel} {M d : ℕ} {α B δ x : ℝ} {X : ℕ → ℝ}
    {S : ℕ → SiteData L} {E : ℕ → FitData L} {w : ℕ → (ι → ZMod M) → ℂ}

theorem class_replacement_unconditional
    (h : Geometry K u) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (hB : 1 ≤ B) (hX : Tendsto X atTop atTop)
    (hs : Growing L X S α) (hw : BoundedWeight w)
    (he : ∀ᶠ i in atTop, Fitted L (S i) (E i) (X i) B) (d : ℕ) :
    RegionSmall K X d (fun i n => productRow L u (S i) (w i) n -
      productModel L u (X i) α (S i) (E i) (w i) n) :=
  class_replacement (fun _ _ => nonvanishing) h hM hα hu hB hX hs hw he d
end AffineElliott
end

section
-- multi_observation_unconditional
namespace AffineElliott
open Real Directions
variable {ι G : Type} [Fintype ι] [Fintype G] {K : Set (ι → ℝ)} {u : G → ι → ℤ}
    {L : G → Parallel} {M d : ℕ} {α B δ x : ℝ} {X : ℕ → ℝ}
    {S : ℕ → SiteData L} {E : ℕ → FitData L} {w : ℕ → (ι → ZMod M) → ℂ}

theorem multi_observation_unconditional
    (h : Geometry K u) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (hX : Tendsto X atTop atTop)
    {y : ℕ → CutData L} (hy : ∀ j, Cutoffs X (fun i => y i j) α) (hw : BoundedWeight w)
    (A : ℕ → ObsData L) (d : ℕ) :
    RegionSmall K X d (fun i n => observations L u (A i) (y i) (w i) n -
      w i (reduce M n) * expectations L (A i) (X i) (y i)) :=
  multi_observation (fun _ _ => nonvanishing) h hM hα hu hX hy hw A d
end AffineElliott
end

section
-- multi_formula_unconditional
namespace AffineElliott
open Real Directions
variable {ι G : Type} [Fintype ι] [Fintype G] {K : Set (ι → ℝ)} {u : G → ι → ℤ}
    {L : G → Parallel} {M d : ℕ} {α B δ x : ℝ} {X : ℕ → ℝ}
    {S : ℕ → SiteData L} {E : ℕ → FitData L} {w : ℕ → (ι → ZMod M) → ℂ}
open MeasureTheory

theorem multi_formula_unconditional
    [NeZero M] (h : Geometry K u)
    (hα : 0 < α) (hu : α ≤ 1) (hB : 1 ≤ B) (hX : Tendsto X atTop atTop)
    (hs : Growing L X S α) (hw : BoundedWeight w)
    (he : ∀ᶠ i in atTop, Fitted L (S i) (E i) (X i) B) :
    Tendsto (fun i => (∑ n ∈ points K (X i), productRow L u (S i) (w i) n) /
        (X i:ℂ)^Fintype.card ι -
      scalar L (X i) α (S i) (E i) * (∫ z in K, motion L u (X i) (E i) z) *
        jointHaar L u (rebased L (X i) α (S i) (E i)) (E i) (splitScale (X i) 1) (w i))
      atTop (𝓝 0) :=
  multi_formula (fun _ _ => nonvanishing) h hα hu hB hX hs hw he
end AffineElliott
end

section
-- multi_inverse_unconditional
namespace AffineElliott
open Real Directions
variable {ι G : Type} [Fintype ι] [Fintype G] {K : Set (ι → ℝ)} {u : G → ι → ℤ}
    {L : G → Parallel} {M d : ℕ} {α B δ x : ℝ} {X : ℕ → ℝ}
    {S : ℕ → SiteData L} {E : ℕ → FitData L} {w : ℕ → (ι → ZMod M) → ℂ}

theorem multi_inverse_unconditional
    (h : Geometry K u) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (d : ℕ) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x → ∀ s : SiteData L, Admissible L s x α B →
      ∀ w : (ι → ZMod M) → ℂ, (∀ r, ‖w r‖ ≤ 1) →
        δ ≤ regionNorm K (d+1) (productRow L u s w) x →
        Found K x B (productRow L u s w) ∧
        ∃ e : FitData L, Fitted L s e x B ∧ ∀ j r,
          |(e j r).t| ≤ amplification (beta (L j).a (L j).b) * B * x^(L j).k :=
  multi_inverse (fun _ _ => nonvanishing) h hM hα hu d hδ
end AffineElliott
end

section
-- local_array_unconditional
namespace AffineElliott
open Real
variable {X Y : ℕ → ℝ} {s : ℕ → Chowla.Signal} {H : ℕ → ℕ}

theorem local_array_unconditional
    (hs : ArrayControl X s) (hy : Comparable X Y)
    (hh : Tendsto H atTop atTop) (hle : ∀ᶠ i in atTop, (H i:ℝ) ≤ Y i) :
    (∀ j : ℕ, 1 ≤ j → ∀ q : ℝ, 0 ≤ q →
      Tendsto (fun i => nilAverage (s i) j q (Y i) (H i)) atTop (𝓝 0)) ∧
    (∀ d : ℕ, 2 ≤ d → Tendsto (fun i => arrayAverage (s i) d (Y i) (H i)) atTop (𝓝 0)) :=
  local_array nonvanishing hs hy hh hle
end AffineElliott
end

section
-- exterior_means_unconditional
namespace AffineElliott
open Real MeasureTheory LimitLaw
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Slice Ω}
    {X : ℕ → ℝ} {s : ℕ → Chowla.Signal} {d : ℕ → ℕ → ℂ} [IsFiniteMeasure μ]

theorem exterior_means_unconditional
    (hs : ArrayControl X s) (hd : ∀ i n, 0 < n → ‖d i n‖ = 1)
    (h : IsLimit μ T X s d) : Exterior μ T 0 :=
  exterior_means nonvanishing hs hd h
end AffineElliott
end

section
-- recovery_unconditional
namespace AffineElliott
open Real MeasureTheory LimitLaw
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Slice Ω}
    {X : ℕ → ℝ} {s : ℕ → Chowla.Signal} {d : ℕ → ℕ → ℂ} {Y : Type*} [MeasurableSpace Y]

theorem recovery_unconditional
    [IsFiniteMeasure μ]
    (hs : ArrayControl X s) (hd : ∀ i n, 0 < n → ‖d i n‖ = 1)
    (h : IsLimit μ T X s d) (S : Y → Y) (D : ℕ → Ω → Y) (φ : ℕ → ℂ) :
    Recover μ S D φ (μ[T.letter 0 | field T {0}ᶜ]) :=
  recovery nonvanishing hs hd h S D φ
end AffineElliott
end

section
-- marked_law_unconditional
namespace AffineElliott
open Real MeasureTheory LimitLaw
open Chowla (Signal)
variable {r : ℕ} {Q ε : ℝ}

theorem marked_law_unconditional
    (hr : 1 ≤ r) (hQ : 0 ≤ Q) (hε : 0 < ε) :
    ∀ᶠ P : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsFiniteMeasure μ] {T : Slice Ω} {X : ℕ → ℝ} {s : ℕ → Signal} {d : ℕ → ℕ → ℂ},
      ArrayControl X s → (∀ i n, 0 < n → ‖d i n‖ = 1) →
      IsLimit μ T X s d → 2*T.hi ≤ 5*T.lo →
      |∫ y, sSup (correlations T P r Q y) ∂μ| < ε :=
  marked_law nonvanishing hr hQ hε
end AffineElliott
end

section
-- terminal_dyad_unconditional
namespace AffineElliott
open Real LastBlock Chowla.Terminal
open Chowla (Signal)
variable {X Z : ℕ → ℝ} {σ : ℕ → Signal} {E a b B C : ℝ} {k : ℕ}

theorem terminal_dyad_unconditional
    (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s m : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
      maximal ⟨σ i,Z i,P,Q,h,S,j⟩ s m (log (rate (Z i) k)) ≤ 1/rate (Z i) k :=
  terminal_dyad nonvanishing hs hn ha hb hB hC j s m hk
end AffineElliott
end

section
-- archimedean_power_unconditional
namespace AffineElliott
open Real LastBlock Chowla.Terminal
open Chowla (Signal)
variable {X : ℕ → ℝ} {σ : ℕ → Signal}

theorem archimedean_power_unconditional
    (hs : ArrayControl X σ) :
    ∃ β : ℝ, 0 < β ∧ ∀ {Z : ℕ → ℝ} {E a b B C G : ℝ}, Near X Z E →
      0 < a → 1000000 ≤ b → b ≤ B → 0 < C → 0 ≤ G → ∀ j : ℕ,
        ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
          Sharp ⟨σ i,Z i,P,Q,h,S,j⟩ G ((P:ℝ)^β) :=
  archimedean_power nonvanishing hs
end AffineElliott
end

section
-- terminal_zero_unconditional
namespace AffineElliott
open Real LastBlock Chowla.Terminal
open Chowla (Signal)
variable {X : ℕ → ℝ} {σ : ℕ → Signal}

theorem terminal_zero_unconditional
    (hs : ArrayControl X σ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {Z : ℕ → ℝ} {E a b B C : ℝ}, Near X Z E →
      0 < a → 1000000 ≤ b → b ≤ B → 0 < C → ∀ j : ℕ,
        ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
          ∀ s m : ℕ, s = 0 ∨ m = 0 →
            maximal ⟨σ i,Z i,P,Q,h,S,j⟩ s m (log ((P:ℝ)^η)) ≤ 1/(P:ℝ)^η :=
  terminal_zero nonvanishing hs
end AffineElliott
end

section
-- twisted_power_unconditional
namespace AffineElliott
open Real LastBlock Chowla.Terminal
open Chowla (Signal)
variable {X : ℕ → ℝ} {σ : ℕ → Signal}

theorem twisted_power_unconditional
    (hs : ArrayControl X σ)
    {F : ℝ} (hF : 0 < F) :
    ∃ η : ℝ, 0 < η ∧ ∀ {Z : ℕ → ℝ} {E a b B C G : ℝ}, Near X Z E →
      0 < a → 1000000 ≤ b → b ≤ B → 0 < C → 0 ≤ G → ∀ j : ℕ,
        ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
          TwistedBound ⟨σ i,Z i,P,Q,h,S,j⟩ ((X i)^G) (((P:ℝ)^η)^F) :=
  twisted_power nonvanishing hs hF
end AffineElliott
end

section
-- terminal_polynomial_unconditional
namespace AffineElliott
open Real LastBlock Chowla.Terminal
open Chowla (Signal)
variable {X Z : ℕ → ℝ} {σ : ℕ → Signal} {E a b B C : ℝ}

theorem terminal_polynomial_unconditional
    (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C) (j s : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
      LastBlock.average ⟨σ i,Z i,P,Q,h,S,j⟩ (PolynomialClass s h ((P:ℝ)^η)) ≤ 1/(P:ℝ)^η :=
  terminal_polynomial nonvanishing hs hn ha hb hB hC j s
end AffineElliott
end

section
-- terminal_commutative_unconditional
namespace AffineElliott
open Real LastBlock Chowla.Terminal
open Chowla (Signal)
variable {X Z : ℕ → ℝ} {σ : ℕ → Signal} {E a b B C : ℝ}

theorem terminal_commutative_unconditional
    (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C) (j s m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
      LastBlock.average ⟨σ i,Z i,P,Q,h,S,j⟩ (CommutativeClass s m h (log ((P:ℝ)^η))) ≤ 1/(P:ℝ)^η :=
  terminal_commutative nonvanishing hs hn ha hb hB hC j s m
end AffineElliott
end

section
-- terminal_small_unconditional
namespace AffineElliott
open Real LastBlock Chowla.Terminal
open Chowla (Signal)
variable {X Z : ℕ → ℝ} {σ : ℕ → Signal} {E a b B C : ℝ}

theorem terminal_small_unconditional
    (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s m : ℕ) (hl : s ≤ 1 ∨ m ≤ 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
      maximal ⟨σ i,Z i,P,Q,h,S,j⟩ s m (log ((P:ℝ)^η)) ≤ 1/(P:ℝ)^η :=
  terminal_small nonvanishing hs hn ha hb hB hC j s m hl
end AffineElliott
end

section
-- terminal_stretched_unconditional
namespace AffineElliott
open Real LastBlock Chowla.Terminal
open Chowla (Signal)
variable {X Z : ℕ → ℝ} {σ : ℕ → Signal} {E a b B C : ℝ}

theorem terminal_stretched_unconditional
    (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
      maximal ⟨σ i,Z i,P,Q,h,S,j⟩ s m ((log P)^δ) ≤ 1/exp ((log P)^δ) :=
  terminal_stretched nonvanishing hs hn ha hb hB hC j s m
end AffineElliott
end

section
-- varying_cutoff_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}

theorem varying_cutoff_unconditional
    (ha : Forms a b) (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ᶠ X : ℝ in atTop, ∀ A : ℝ, A₀ ≤ A →
      ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ),
      (∀ j, MultiplicativeDisk (f j)) → Weight M w →
      (∃ j, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ A → ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        |t| ≤ A*X^(k-1) → A ≤ √(distSq (f j) (twist χ t) X)) →
      ‖partialSum (entry a b f w) ⌊X⌋₊‖ ≤ η*X :=
  varying_cutoff nonvanishing ha hM hη
end AffineElliott
end

section
-- asymptotic_elliott_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}

theorem asymptotic_elliott_unconditional
    (ha : Forms a b) (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A X : ℝ, A₀ ≤ A → A ≤ X →
      ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ),
      (∀ j, MultiplicativeDisk (f j)) → Weight M w →
      (∃ j, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ A → ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        |t| ≤ A*X^(k-1) → A ≤ √(distSq (f j) (twist χ t) X)) →
      ‖partialSum (entry a b f w) ⌊X⌋₊ / (X:ℂ)‖ ≤ η :=
  asymptotic_elliott nonvanishing ha hM hη
end AffineElliott
end

section
-- varying_primitive_unconditional
namespace AffineElliott
open Real
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}

theorem varying_primitive_unconditional
    (ha : Forms a b) (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ᶠ X : ℝ in atTop, ∀ A : ℝ, A₀ ≤ A →
      ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ),
      (∀ j, MultiplicativeDisk (f j)) → Weight M w →
      (∃ j, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ A → ∀ χ : DirichletCharacter ℂ q,
        χ.IsPrimitive → ∀ t : ℝ,
        |t| ≤ A*X^(k-1) → A ≤ distSq (f j) (twist χ t) X) →
      ‖partialSum (entry a b f w) ⌊X⌋₊‖ ≤ η*X :=
  varying_primitive nonvanishing ha hM hη
end AffineElliott
end

section
-- kmt_elliott_unconditional
namespace AffineElliott
open Real
variable {k : ℕ}

theorem kmt_elliott_unconditional
    (hk : 0 < k) {h : Fin k → ℕ} (hh : Function.Injective h)
    {η : ℝ} (hη : 0 < η) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A X : ℝ, A₀ ≤ A → A ≤ X →
      ∀ f : Fin k → ℕ → ℂ, (∀ j, MultiplicativeDisk (f j)) →
      (∀ q : ℕ, 0 < q → (q:ℝ) ≤ A → ∀ χ : DirichletCharacter ℂ q,
        A ≤ sInf ((fun t : ℝ => √(distSq (f ⟨0,hk⟩) (twist χ t) X)) ''
          {t : ℝ | |t| ≤ A*X^(k-1)})) →
      ‖(∑ n ∈ Icc 1 ⌊X⌋₊, ∏ i, f i (n+h i)) / (X:ℂ)‖ ≤ η :=
  kmt_elliott nonvanishing hk hh hη
end AffineElliott
end

section
-- corrected_elliott_unconditional
namespace AffineElliott
open Real
variable {k : ℕ} {b : Fin k → ℤ}

theorem corrected_elliott_unconditional
    (hb : Function.Injective b) (g : Fin k → ℕ → ℂ)
    (hg : ∀ i, MultiplicativeDisk (g i))
    (h : ∃ j, ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q,
      Tendsto (fun X : ℝ => sInf ((fun t : ℝ => √(distSq (g j) (twist χ t) X)) ''
        {t : ℝ | |t| ≤ X})) atTop atTop) :
    Tendsto (fun X : ℝ =>
      (∑ n ∈ Icc 1 ⌊X⌋₊, ∏ i, positivePart (g i) ((n:ℤ) + b i).toNat) /
        (⌊X⌋₊:ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun X : ℝ =>
      (∑ n ∈ Icc 1 ⌊X⌋₊, (∏ i, positivePart (g i) ((n:ℤ) + b i).toNat) / (n:ℂ)) /
        ((∑ n ∈ Icc 1 ⌊X⌋₊, 1/(n:ℝ)):ℂ)) atTop (𝓝 0) :=
  corrected_elliott nonvanishing hb g hg h
end AffineElliott
end

end
