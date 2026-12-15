module

public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! # Affine correlations, the simultaneous inverse assertion and strong aperiodicity -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- An integral affine form, with arguments outside the positive integers
sent to zero. Every correlation below gives these terms weight zero. -/
def lin (a : ℕ) (b : ℤ) (n : ℕ) : ℕ := ((a:ℤ)*n+b).toNat

/-- The translation parameter of a form, so its root is the negative of this number. -/
def beta {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (j : Fin k) : ℝ := b j / (a j:ℝ)

/-- A fixed nonempty list of positive-slope affine forms with distinct roots. -/
def Forms {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) :=
  0 < k ∧ (∀ j, 0 < a j) ∧ Function.Injective (beta a b)

/-- One-bounded multiplicativity on positive integers. No complete
multiplicativity and no restriction at zero are imposed. -/
def MultiplicativeDisk (f : ℕ → ℂ) :=
  f 1 = 1 ∧ (∀ n, 0<n → ‖f n‖ ≤ 1) ∧
    ∀ m n, 0<m → 0<n → m.Coprime n → f (m*n) = f m*f n

/-- A periodic complex weight on nonnegative integers. A restriction of
any integer-periodic weight suffices because only positive n occur. -/
def Weight (M : ℕ) (w : ℕ → ℂ) := Function.Periodic w M ∧ ∀ n, ‖w n‖ ≤ 1

/-- Full small-prime part, retaining the exact valuations. -/
def smooth (y : ℝ) (m : ℕ) :=
  ∏ p ∈ m.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ y), p ^ m.factorization p

/-- Full large-prime part, also with multiplicity. -/
def rough (y : ℝ) (m : ℕ) :=
  ∏ p ∈ m.primeFactors.filter (fun p : ℕ => y < (p:ℝ)), p ^ m.factorization p

/-- At zero the term is omitted by setting it to zero. -/
def positivePart (f : ℕ → ℂ) (m : ℕ) := if m = 0 then 0 else f m

/-- Each large-prime part is tested by an arbitrary disk-valued function. -/
def marked (y : ℝ) (f B : ℕ → ℂ) :=
  positivePart (fun m => f (smooth y m) * B (rough y m))

/-- The pointwise product in the unmarked mean. -/
def entry {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ)
    (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ) (n : ℕ) :=
  w n * ∏ j, positivePart (f j) (lin (a j) (b j) n)

/-- Prefix sum up to an integer cutoff. -/
def partialSum (g : ℕ → ℂ) (N : ℕ) := ∑ n ∈ Icc 1 N, g n

/-- Unnormalized correlation on the chosen set of integers. -/
def markedSum {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ)
    (f B : Fin k → ℕ → ℂ) (y : Fin k → ℝ) (w : ℕ → ℂ) (I : Finset ℕ) :=
  ∑ n ∈ I, w n * ∏ j, marked (y j) (f j) (B j) (lin (a j) (b j) n)

/-- All integer intervals contained in the specified dyadic range, with
either choice of real endpoint convention allowed. -/
def InScale (X : ℝ) (I : Finset ℕ) :=
  Set.OrdConnected (I : Set ℕ) ∧ ∀ n ∈ I, X ≤ n ∧ (n:ℝ) ≤ 2*X

/-- The archimedean twist on the positive integers. -/
def twist {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :=
  χ n * (n:ℂ)^((t:ℂ)*Complex.I)

/-- Sum over positive rational primes, including equality at the cutoff. -/
def primes (Y : ℝ) := (range (⌊Y⌋₊+1)).filter Nat.Prime

/-- Squared pretentious distance. -/
def distSq (f g : ℕ → ℂ) (Y : ℝ) :=
  ∑ p ∈ primes Y, (1 - (f p * conj (g p)).re)/(p:ℝ)

/-- Strong nonpretentiousness in the precise fixed-function form of
Corollary 1.3. Divergence of the square is equivalent to divergence
of the distance. The height cutoff and the prime cutoff are the same. -/
def Strong (f : ℕ → ℂ) :=
  ∀ (q : ℕ), 0<q → ∀ (χ : DirichletCharacter ℂ q) (C : ℝ),
    ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, |t| ≤ T → C < distSq f (twist χ t) T

/-- Moments in the translation parameters. -/
def moment {k : ℕ} (v t : Fin k → ℝ) (l : Fin k) :=
  ∑ j, (v j)^l.val * t j

/-- Simultaneous moment bounds with the scales appropriate to the full interval. -/
def Resonance {k : ℕ} (v t : Fin k → ℝ) (X K : ℝ) :=
  ∀ l : Fin k, |moment v t l| ≤ K * X^l.val

/-- The character is taken at its conductor, which may be one. -/
def Close (f : ℕ → ℂ) (Y K t : ℝ) :=
  ∃ q : ℕ, 0<q ∧ (q:ℝ) ≤ K ∧ ∃ χ : DirichletCharacter ℂ q,
    χ.IsPrimitive ∧ distSq f (twist χ t) Y ≤ K

/-- The principal conclusion before extracting the individual heights. -/
def Simultaneous {k : ℕ} (v : Fin k → ℝ) (f : Fin k → ℕ → ℂ) (y : Fin k → ℝ)
    (X K : ℝ) :=
  ∃ t : Fin k → ℝ, Resonance v t X K ∧ ∀ j, Close (f j) (y j) K (t j)

/-- The dyadic inverse theorem at fixed forms and period, for all admissible
variable choices, with marks. The large-mean threshold is unnormalized by X
on both sides of the comparison. -/
def InverseAt {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (α : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 1 ≤ K ∧
    ∀ᶠ X : ℝ in atTop, ∀ (I : Finset ℕ), InScale X I →
      ∀ f B : Fin k → ℕ → ℂ, (∀ j, MultiplicativeDisk (f j)) →
      (∀ j n, 0<n → ‖B j n‖ ≤ 1) → ∀ w : ℕ → ℂ, Weight M w →
      ∀ y : Fin k → ℝ, (∀ j, exp ((log X)^α) ≤ y j ∧ y j ≤ X) →
      δ * X ≤ ‖markedSum a b f B y w I‖ → Simultaneous (beta a b) f y X K

/-- Theorem 1.1 of the source. This declaration is a proposition, with no
proof or assumption asserting its truth. -/
def SimultaneousInverse :=
  ∀ (k : ℕ) (a : Fin k → ℕ) (b : Fin k → ℤ), Forms a b →
    ∀ M : ℕ, 0<M → ∀ α : ℝ, 0<α → α ≤ 1 → InverseAt a b M α

/-- Failure of approximation by all characters at a variable threshold.
Here imprimitive characters are included. -/
def Far (f : ℕ → ℂ) (A T : ℝ) :=
  ∀ q : ℕ, 0 < q → (q:ℝ) ≤ A → ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
    |t| ≤ T → A ≤ distSq f (twist χ t) T

end
end AffineElliott
end
