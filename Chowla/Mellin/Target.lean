/- Modified for complex arrays and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.Mellin.Basic
public import Chowla.Ladder.Array
public import Chowla.MarkedArithmetic.Bands
public import Chowla.PrimeTwist.PrimeCount

/-! # The uniform periodic and Archimedean estimate -/

set_option linter.concreteInstances false

@[expose] public noncomputable section
open Finset
namespace Chowla.Mellin
open MarkedArithmetic PrimeTwist

/-- The interval family and each periodic weight may be selected after X.
The Archimedean parameter τ is common to every interval in the family. -/
def Target [σ₀ : Signal] (ι : Type*) (X C B U : ℝ) (j : ℕ) : Prop :=
  ∀ {S : Finset ℕ} {P D Q H K τ : ℝ},
    BandBounds S P D H → BandBounds (dyadicPrimes Q) P Q H →
    D ≤ Q → Disjoint S (dyadicPrimes Q) →
    (Real.log X)^44 ≤ Q → Q ≤ X^((1:ℝ)/10) →
    Real.log Q ≤ B * Ladder.R X →
    3*(H*(2+2*((j:ℝ)+1)))^(j+1) ≤ U →
    1 ≤ K → K < P → K ≤ U → |τ| ≤ X^C →
    ∀ {A : Finset ι} {B : ι → Finset ℕ}, Windows A B X → A.card * Q^5 * K ≤ X →
    ∀ (q : ι → ℕ) (ψ : ι → ℕ → ℂ),
      (∀ i ∈ A, 0 < q i ∧ (q i : ℝ) ≤ K) →
      (∀ i ∈ A, Function.Periodic (ψ i) (q i)) →
      (∀ i ∈ A, ∀ n, ‖ψ i n‖ ≤ 1) →
      ∑ i ∈ A, ‖∑ n ∈ B i, tagged S (dyadicPrimes Q) j n * ψ i n *
        (n:ℂ)^((τ:ℂ)*Complex.I)‖ ≤ X*(10^20 / U)*K^2

end Chowla.Mellin
