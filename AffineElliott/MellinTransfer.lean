module

public import AffineElliott.BlockTransfer
public import Chowla.Mellin.Archimedean

/-! # Periodic tests at all polynomial heights for complex arrays -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla (Signal)
open Chowla.Terminal (rate)
open Chowla.Mellin (Target)

/-- The disjoint-window conclusion with no coherence between different outer
indices. The character, period and cut may vary between adjacent windows.
The Archimedean frequency is common to the family. -/
theorem array_mellin (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (ι : Type*) {X : ℕ → ℝ} {s : ℕ → Signal} (h : ArrayControl X s)
    {C : ℝ} (hC : 0 ≤ C) (B : ℝ) (j k : ℕ) :
    ∀ᶠ i in atTop, @Target (s i) ι (X i) C B (rate (X i) k) j :=
  (tendsto_arrays h).eventually (Chowla.Mellin.eventually_target hGRH ι C B hC j k)

/-- A saving tending to infinity absorbs the square of the varying period
bound and still leaves an arbitrarily prescribed loss index. -/
theorem array_mellin_margin (k : ℕ) :
    ∀ᶠ X : ℝ in atTop, 10^20 * rate X k ^ 3 ≤ rate X (k+2) :=
  Chowla.Terminal.period_room k

end
end AffineElliott
end
