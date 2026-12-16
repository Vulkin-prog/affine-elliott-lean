module

public import AffineElliott.InducedDistance

/-! # Uniform divergence with bounded conductor and arbitrary level -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open DirichletCharacter

variable {f : ℕ → ℂ}

/-- A bound on the conductor suffices. The modulus and the excluded
primes may be chosen anew at each X, without any size bound. -/
def ConductorDivergence (f : ℕ → ℂ) : Prop :=
  ∀ A B : ℝ, ∀ d : ℕ, 0 < d →
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q,
      (χ.conductor:ℝ) ≤ A → ∀ t : ℝ, |t| ≤ X^d → B < distSq f (twist χ t) X

/-- One can minimize over all induced characters already at the level
of the local summands. Only primitive characters appear in this test. -/
def PositiveDivergence (f : ℕ → ℂ) : Prop :=
  ∀ A B : ℝ, ∀ d : ℕ, 0 < d →
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ A → ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → ∀ t : ℝ, |t| ≤ X^d → B < positiveCost f (twist χ t) X

theorem strong_iff_conductor (hf : MultiplicativeDisk f) :
    Strong f ↔ ConductorDivergence f := by
  constructor
  · intro hs A B d hd
    filter_upwards [(tendsto_pow_atTop hd.ne').eventually
      (strong_uniform hs A (2*B+4*d)), eventually_gt_atTop 1]
      with X h hx q hq χ hc t ht
    have h₁ := h χ.conductor (Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hq)
      hc χ.primitiveCharacter t ht
    have h₂ := raise_cutoff hf χ.primitiveCharacter t hx (d:=d) le_rfl
    linarith [primitive_double hf χ t X]
  · intro h q hq χ B
    filter_upwards [h q B 1 Nat.one_pos] with X hx t ht
    exact hx q hq χ (Nat.cast_le.mpr (Nat.le_of_dvd hq χ.conductor_dvd_level))
      t (by simpa)

theorem conductor_iff_positive (f : ℕ → ℂ) :
    ConductorDivergence f ↔ PositiveDivergence f := by
  constructor
  · intro h A B d hd
    filter_upwards [h A B d hd] with X hx q hq hu χ hp t ht
    obtain ⟨b,hb,hc,he⟩ := positiveCost_minimum f hq χ t X
    let _ : NeZero b := ⟨hb.ne'⟩
    rw [← he]
    refine hx b hb _ ?_ t ht
    rwa [χ.conductor_changeLevel hc,(isPrimitive_def _).mp hp]
  · intro h A B d hd
    filter_upwards [h A B d hd] with X hx q hq χ hc t ht
    let _ : NeZero q := ⟨hq.ne'⟩
    have he := positiveCost_le f χ.primitiveCharacter χ.conductor_dvd_level t X
    rw [χ.changeLevel_primitiveCharacter] at he
    exact lt_of_lt_of_le (hx χ.conductor (Nat.pos_of_ne_zero χ.conductor_ne_zero)
      hc _ χ.primitiveCharacter_isPrimitive t ht) he

theorem strong_iff_positive (hf : MultiplicativeDisk f) :
    Strong f ↔ PositiveDivergence f :=
  (strong_iff_conductor hf).trans (conductor_iff_positive f)

end
end AffineElliott
end
