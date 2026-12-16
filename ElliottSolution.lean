module

public import AffineElliott.AsymptoticElliott
public import AffineElliott.CorrectedElliott
public import AffineElliott.Separate
public import AffineElliott.IndependentCuts
public import AffineElliott.PersistentBias
public import AffineGRH.New.Main

/-! # Proofs of the principal affine correlation statements -/

open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section

namespace Registration

variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ A : ℝ}

/-- Theorem 1.1. A large marked correlation forces simultaneous
approximation and cancellation of the first k moments of the heights. -/
theorem inverse : SimultaneousInverse :=
  simultaneous_inverse New.grh

/-- The final assertion of Theorem 1.1. The extra constant depends only
on the list of translations of the forms. -/
theorem heights {v : Fin k → ℝ} (hv : Function.Injective v) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (t : Fin k → ℝ) (X K : ℝ), 1 ≤ X → 0 ≤ K →
      Resonance v t X K → ∀ j, |t j| ≤ C * K * X^(k-1) :=
  ⟨amplification v, amplification_ge v, fun _ _ _ hx hK hr j => height_bound hv hx hK hr j⟩

/-- Corollary 1.2 with a periodic weight. The functions can change
with the cutoff, and A is fixed before passing to large X. -/
theorem varying
    (_hk : 2 ≤ k) (ha : Forms a b) (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      ∀ᶠ X : ℝ in atTop, ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ),
        (∀ j, MultiplicativeDisk (f j)) → Weight M w →
        (∃ j, Far (f j) A (A*X^(k-1))) →
        ‖partialSum (entry a b f w) ⌊X⌋₊‖ ≤ η*X :=
  varying_functions New.grh ha hM hη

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
  kmt_elliott New.grh hk hh hη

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
  corrected_elliott New.grh hb g hg h

/-- Corollary 1.3. One fixed strongly nonpretentious factor forces
ordinary cancellation. The remaining factors and the weight can vary. -/
theorem ordinary
    (ha : Forms a b) (hM : 0 < M)
    {j : Fin k} {g : ℕ → ℂ} (hs : Strong g)
    (f : ℝ → Fin k → ℕ → ℂ) (w : ℝ → ℕ → ℂ)
    (hf : ∀ X, ∀ i, MultiplicativeDisk (f X i)) (hw : ∀ X, Weight M (w X))
    (he : ∀ X, f X j = g) :
    Tendsto (fun X : ℝ => partialSum (entry a b (f X) (w X)) ⌊X⌋₊ / (X:ℂ)) atTop (𝓝 0) :=
  elliott_ordinary New.grh ha hM hs f w hf hw he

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
  elliott_log New.grh ha hM hs huv hm f w hf hw hj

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
  separate_observations New.grh ha hM hα hu hδ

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
  independent_cutoffs hA he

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
  prime_bias_criterion New.grh hg hm ξ hξ u h

end Registration
end
end AffineElliott
end
