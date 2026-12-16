module

public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.CStarAlgebra.Classes

/-! # Affine correlations of multiplicative functions

The opening results of Brice Pouly's paper, two explicit conjecture
formulations and an additional criterion using prime values. Limits on the outer
real scale are at positive infinity. The integer arguments are positive.
The predicates below specify the parameters that can vary at each scale.
-/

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
  f 1 = 1 ∧ (∀ n, 0 < n → ‖f n‖ ≤ 1) ∧
    ∀ m n, 0 < m → 0 < n → m.Coprime n → f (m*n) = f m*f n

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
  ∀ (q : ℕ), 0 < q → ∀ (χ : DirichletCharacter ℂ q) (C : ℝ),
    ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, |t| ≤ T → C < distSq f (twist χ t) T

/-- Moments in the translation parameters. -/
def moment {k : ℕ} (v t : Fin k → ℝ) (l : Fin k) :=
  ∑ j, (v j)^l.val * t j

/-- Simultaneous moment bounds with the scales appropriate to the full interval. -/
def Resonance {k : ℕ} (v t : Fin k → ℝ) (X K : ℝ) :=
  ∀ l : Fin k, |moment v t l| ≤ K * X^l.val

/-- The character is taken at its conductor, which may be one. -/
def Close (f : ℕ → ℂ) (Y K t : ℝ) :=
  ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ K ∧ ∃ χ : DirichletCharacter ℂ q,
    χ.IsPrimitive ∧ distSq f (twist χ t) Y ≤ K

/-- The principal conclusion before extracting the individual heights. -/
def Simultaneous {k : ℕ} (v : Fin k → ℝ) (f : Fin k → ℕ → ℂ) (y : Fin k → ℝ)
    (X K : ℝ) :=
  ∃ t : Fin k → ℝ, Resonance v t X K ∧ ∀ j, Close (f j) (y j) K (t j)

/-- The dyadic inverse theorem at fixed forms and period, for all admissible
variable choices, with marks. We compare the unnormalized sum with δ times X. -/
def InverseAt {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (α : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 1 ≤ K ∧
    ∀ᶠ X : ℝ in atTop, ∀ (I : Finset ℕ), InScale X I →
      ∀ f B : Fin k → ℕ → ℂ, (∀ j, MultiplicativeDisk (f j)) →
      (∀ j n, 0 < n → ‖B j n‖ ≤ 1) → ∀ w : ℕ → ℂ, Weight M w →
      ∀ y : Fin k → ℝ, (∀ j, exp ((log X)^α) ≤ y j ∧ y j ≤ X) →
      δ * X ≤ ‖markedSum a b f B y w I‖ → Simultaneous (beta a b) f y X K

/-- Theorem 1.1 of the source. This declaration is a proposition, with no
proof or assumption asserting its truth. -/
def SimultaneousInverse :=
  ∀ (k : ℕ) (a : Fin k → ℕ) (b : Fin k → ℤ), Forms a b →
    ∀ M : ℕ, 0 < M → ∀ α : ℝ, 0 < α → α ≤ 1 → InverseAt a b M α

/-- Failure of approximation by all characters at a variable threshold.
Here imprimitive characters are included. -/
def Far (f : ℕ → ℂ) (A T : ℝ) :=
  ∀ q : ℕ, 0 < q → (q:ℝ) ≤ A → ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
    |t| ≤ T → A ≤ distSq f (twist χ t) T

/-- Harmonic mass of the integer window (a,b]. -/
def mass (a b : ℕ) := ∑ n ∈ Ioc a b, 1/(n:ℝ)

/-- Unnormalized logarithmic window. -/
def logSum (g : ℕ → ℂ) (a b : ℕ) := ∑ n ∈ Ioc a b, g n/(n:ℂ)

/-- Normalized harmonic sample, with value zero on an empty window. -/
def logMean (g : ℕ → ℂ) (U V : ℝ) := logSum g ⌊U⌋₊ ⌊V⌋₊ / (mass ⌊U⌋₊ ⌊V⌋₊:ℂ)

/-- Integer points in a real interval of either endpoint convention.
An interval consisting of one point and an empty interval are both allowed. -/
def IntervalPoints (a b : ℝ) (S : Finset ℕ) :=
  (∀ n ∈ S, a ≤ (n:ℝ) ∧ (n:ℝ) ≤ b) ∧
    ∀ n : ℕ, a < n → (n:ℝ) < b → n ∈ S

/-- The average of a periodic weight over a complete cycle. -/
def cycle (q : ℕ) (f : ℕ → ℂ) : ℂ := (∑ n ∈ range q, f n)/q

/-- Liouville's function, with complex values. -/
def liou (n : ℕ) : ℂ := ArithmeticFunction.liouville n

/-- The bit is set for a negative Liouville sign. -/
def signBit (n : ℕ) := decide (liou n = -1)

/-- The second input records the sign. False is +1 and true is -1. -/
structure Observation where
  test : ℕ → Bool → ℂ
  bound : ∀ d, 0 < d → ∀ b, ‖test d b‖ ≤ 1

/-- Evaluate both coordinates at a positive integer and omit zero. -/
def Observation.value (A : Observation) (y : ℝ) :=
  positivePart (fun n => A.test (rough y n) (signBit n))

/-- The scalar in Theorem 1.4, averaged over the two fair signs and
the initial interval with real upper endpoint X. -/
def Observation.mean (A : Observation) (X y : ℝ) :=
  (∑ n ∈ Ioc 0 ⌊X⌋₊, ∑ b, A.test (rough y n) b) / (((2:ℕ):ℂ) * (X:ℂ))

/-- The raw sum without placing structure on the site functions. -/
def joint {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (F : Fin k → ℕ → ℂ)
    (w : ℕ → ℂ) (I : Finset ℕ) :=
  ∑ n ∈ I, w n * ∏ j, F j (lin (a j) (b j) n)

/-- Both forms in the counterexample have slope one. -/
def stepSlope (_ : Fin 2) : ℕ := 1

/-- The two forms are n and n+1. -/
def stepShift (j : Fin 2) := (j.val:ℤ)

namespace Registration

variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ A : ℝ}

/-- Theorem 1.1. A large marked correlation forces simultaneous
approximation and cancellation of the first k moments of the heights. -/
theorem inverse : SimultaneousInverse :=
  by sorry

/-- The final assertion of Theorem 1.1. The extra constant depends only
on the list of translations of the forms. -/
theorem heights {v : Fin k → ℝ} (hv : Function.Injective v) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (t : Fin k → ℝ) (X K : ℝ), 1 ≤ X → 0 ≤ K →
      Resonance v t X K → ∀ j, |t j| ≤ C * K * X^(k-1) :=
  by sorry

/-- Corollary 1.2 with a periodic weight. The functions can change
with the cutoff, and A is fixed before passing to large X. -/
theorem varying
    (_hk : 2 ≤ k) (ha : Forms a b) (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      ∀ᶠ X : ℝ in atTop, ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ),
        (∀ j, MultiplicativeDisk (f j)) → Weight M w →
        (∃ j, Far (f j) A (A*X^(k-1))) →
        ‖partialSum (entry a b f w) ⌊X⌋₊‖ ≤ η*X :=
  by sorry

/-- Klurman–Mangerel–Teräväinen, Conjecture 2.12. The prime cutoff is X
while A controls the moduli and the distance itself. -/
theorem asymptotic
    (hk : 0 < k) {h : Fin k → ℕ} (hh : Function.Injective h)
    {η : ℝ} (hη : 0 < η) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A X : ℝ, A₀ ≤ A → A ≤ X →
      ∀ f : Fin k → ℕ → ℂ, (∀ j, MultiplicativeDisk (f j)) →
      (∀ q : ℕ, 0 < q → (q:ℝ) ≤ A → ∀ χ : DirichletCharacter ℂ q,
        A ≤ sInf ((fun t : ℝ => √(distSq (f ⟨0,hk⟩) (twist χ t) X)) ''
          {t : ℝ | |t| ≤ A*X^(k-1)})) →
      ‖(∑ n ∈ Icc 1 ⌊X⌋₊, ∏ i, f i (n+h i)) / (X:ℂ)‖ ≤ η :=
  by sorry

/-- Both parts of Tao–Teräväinen, Conjecture 1.3. The shifts are distinct
integers and both averages have the exact denominator. -/
theorem corrected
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
  by sorry

/-- Corollary 1.3. One fixed strongly nonpretentious factor forces
ordinary cancellation. The remaining factors and the weight can vary. -/
theorem ordinary
    (ha : Forms a b) (hM : 0 < M)
    {j : Fin k} {g : ℕ → ℂ} (hs : Strong g)
    (f : ℝ → Fin k → ℕ → ℂ) (w : ℝ → ℕ → ℂ)
    (hf : ∀ X, ∀ i, MultiplicativeDisk (f X i)) (hw : ∀ X, Weight M (w X))
    (he : ∀ X, f X j = g) :
    Tendsto (fun X : ℝ => partialSum (entry a b (f X) (w X)) ⌊X⌋₊ / (X:ℂ)) atTop (𝓝 0) :=
  by sorry

/-- Corollary 1.3 on windows of divergent harmonic mass. Only the
distinguished function has to remain fixed as the window varies. -/
theorem logarithmic
    (ha : Forms a b) (hM : 0 < M)
    {j : Fin k} {g : ℕ → ℂ} (hs : Strong g)
    {ι : Type} {l : Filter ι} {U V : ι → ℝ} (huv : ∀ᶠ i in l, U i ≤ V i)
    (hm : Tendsto (fun i => mass ⌊U i⌋₊ ⌊V i⌋₊) l atTop)
    (f : ι → Fin k → ℕ → ℂ) (w : ι → ℕ → ℂ)
    (hf : ∀ i j, MultiplicativeDisk (f i j)) (hw : ∀ i, Weight M (w i))
    (hj : ∀ i, f i j = g) :
    Tendsto (fun i => logMean (entry a b (f i) (w i)) (U i) (V i)) l (𝓝 0) :=
  by sorry

/-- Theorem 1.4. The product law is uniform over all observations.
One of the roughness cutoffs may grow arbitrarily slowly. -/
theorem separate
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ j : Fin k, ∀ X : ℝ, Y ≤ X → ∀ y : Fin k → ℝ, Y ≤ y j →
      (∀ l, l ≠ j → exp ((log X)^α) ≤ y l) → (∀ l, y l ≤ X) →
      ∀ (A : Fin k → Observation) (w : ℕ → ℂ), Weight M w →
      ∀ u v : ℝ, X ≤ u → u ≤ v → v ≤ 2*X → ∀ I : Finset ℕ, IntervalPoints u v I →
      ‖joint a b (fun l => (A l).value (y l)) w I / (X:ℂ) -
        ((v-u:ℝ):ℂ) / X * cycle M w * (∏ l, (A l).mean X (y l))‖ ≤ δ :=
  by sorry

/-- The obstruction in Theorem 1.4. One pair of tests works for all
independent cutoffs up to a fixed power of the logarithm. -/
theorem two_slow {A ε : ℝ} (hA : 0 < A) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ B : Fin 2 → Observation,
      ∀ y : Fin 2 → ℝ, (∀ j, 1 ≤ y j) → (∀ j, y j ≤ (log N)^A) →
      (∀ j, ‖(B j).mean N (y j)‖ ≤ ε) ∧
      1/(max 1 A)^2 - ε ≤
      ‖joint stepSlope stepShift (fun l => (B l).value (y l)) (fun _ => 1) (Ico N (N+N)) / (N:ℂ) -
        ((2*(N:ℝ)-N:ℝ):ℂ)/(N:ℂ) * cycle 1 (fun _ => 1) *
        (∏ l, (B l).mean N (y l))‖ :=
  by sorry

/-- A further consequence under an additional hypothesis. If the complex
prime correlation with one fixed primitive twist has modulus at least a
positive multiple of the square root of log log X for every large X,
strong nonpretentiousness is equivalent to divergence from this one twist. -/
theorem prime_bias
    {g : ℕ → ℂ} (hg : MultiplicativeDisk g)
    {m : ℕ} (hm : 0 < m) (ξ : DirichletCharacter ℂ m) (hξ : ξ.IsPrimitive) (u : ℝ)
    (h : ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℝ in atTop,
      η * √(log (log X)) ≤ ‖∑ p ∈ primes X, g p * conj (twist ξ u p) / p‖) :
    Strong g ↔ Tendsto (fun X : ℝ => distSq g (twist ξ u) X) atTop atTop :=
  by sorry

end Registration
end
end AffineElliott
end
