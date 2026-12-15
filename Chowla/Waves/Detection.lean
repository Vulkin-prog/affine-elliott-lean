/- Modified for complex arrays and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.Waves.Scores
public import Chowla.Sieve.Endpoint
public import Chowla.Sieve.Selection
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two independent inputs to ordinary Chowla -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise


open Law Sieve

theorem MarkedDecay.tests {A : Source} {u : Cut} (h : MarkedDecay u A) :
    Sieve.MarkedTests u (fun U => U ∈ A.tests) := h.maximal u

/-- The interval inverse theorem with the harmonic estimate for each fixed witness class. -/
def Detectors (u : Cut) : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ δ : ℝ, 0 < δ →
    ∃ (κ : ℝ) (A : Source), 0 < κ ∧
      (∀ᶠ P : ℕ in atTop, InverseOn j P δ κ (fun U => U ∈ A.tests)) ∧ MarkedDecay u A

theorem Detectors.waveDetection {u : Cut} (hd : Detectors u) (j : ℕ) (hj : 2 ≤ j) :
    Sieve.WaveDetection u j := by
  refine Sieve.waveDetection_of_inverse fun δ hδ => ?_
  obtain ⟨κ,A,hκ,hinv,hm⟩ := hd j hj δ hδ
  exact ⟨κ, (fun U => U ∈ A.tests), hκ, ⟨_,A.zero⟩, fun _ h => A.bound h,hinv,hm.tests⟩

theorem shifted (u : Cut) (hr : Recovery u) (hd : Detectors u) :
    ∀ s : Finset ℕ, s.Nonempty → correlation u s = 0 :=
  shifted_of_recovery_waves u hr hd.waveDetection

end Chowla.Wave
