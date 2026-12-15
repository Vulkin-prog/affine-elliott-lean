module

public import AffineElliott.SampleParameters

/-! # A normalized error independent of the selected divisors -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {s C Q N : ℕ} {A : Finset ℕ} {U V ρ τ η X : ℝ}

theorem budgets_eventually (hQ : 0 < Q) (hη : 0 < η)
    (hs : DivisorSupply A Q U V η) (C : ℕ) :
    ∀ᶠ X : ℝ in atTop,
      sampleMass A C Q ⌊X⌋₊ ≤ 2*(4*C+1:ℝ) * #A * X ∧
      lossBudget A C Q ⌊X⌋₊ U V ≤ 2*η*(4*C+1:ℝ) * #A * X := by
  have hp : 0 < sampleCap C Q := by unfold sampleCap; positivity
  filter_upwards [tendsto_nat_floor_atTop.eventually (hs.2.2 _ hp),eventually_ge_atTop 0]
    with X he hX
  have hμ := hs.2.1
  have hk := divMass_count hQ hs.1
  obtain ⟨h₁,h₂⟩ := he
  unfold sampleCap at h₁ h₂
  push_cast at h₁ h₂
  constructor
  · refine h₁.trans ?_
    calc
      _ = 2*(4*C+1:ℝ) * ((Q:ℝ)*divMass A) * ⌊X⌋₊ := by ring
      _ ≤ _ := by gcongr; exact Nat.floor_le hX
  · refine h₂.trans ?_
    calc
      _ = 2*η*(4*C+1:ℝ) * ((Q:ℝ)*divMass A) * ⌊X⌋₊ := by ring
      _ ≤ _ := by gcongr; exact Nat.floor_le hX

/-- Cost of the finite comparison as a function of the fixed number
and size of the shifts. -/
def sampleFactor (s C : ℕ) : ℝ :=
  8*(4*C+1:ℝ) + 4*s*(4*C+3)*(4*C+1) + 1 + 2*(s+1)*(4*C+1)

theorem sampleFactor_pos (s C : ℕ) : 0 < sampleFactor s C := by
  unfold sampleFactor
  positivity

/-- Simultaneous normalization of the diagonal, letter, reference and
truncation costs. The main term comes with the factor Q times the
actual number of allowed divisors. -/
theorem sample_normalize {Y W S L R : ℝ} (hQ : 0 < Q) (hW : 0 < W)
    (hη : 0 < η) (hc : SampleCosts s η U V ρ τ) (hS : 0 ≤ S)
    (h₁ : S ≤ 2*(4*C+1:ℝ)*W*X) (h₂ : L ≤ 2*η*(4*C+1:ℝ)*W*X)
    (h₃ : R ≤ η*(τ*ρ^s*Q*W)*X)
    (h : τ * ρ^s * Q * W * Y ≤
      2 * τ^2 * (1+(ρ^s)^2*V) * (Q*S) +
      2*ρ * ((s:ℝ)*(4*C+3)*Q * (S / U)) +
      R + τ * ρ^s * Q * (s+1:ℝ) * L) :
    Y ≤ sampleFactor s C * η * X := by
  obtain ⟨_,_,hρ,_,hτ,hb,ha⟩ := hc
  apply le_of_mul_le_mul_left _ (show 0 < τ*ρ^s*Q*W by positivity)
  refine h.trans ?_
  have he₁ := mul_le_mul hb (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg Q))
    (by positivity) (by positivity)
  have he₂ := mul_le_mul ha h₁ hS (by positivity)
  have he₃ := mul_le_mul_of_nonneg_left he₂
    (show 0 ≤ 2*(s:ℝ)*(4*C+3)*Q by positivity)
  have he₄ := mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ τ * ρ^s * Q * (s+1:ℝ) by positivity)
  have he₅ := add_le_add (add_le_add (add_le_add he₁ he₃) h₃) he₄
  unfold sampleFactor
  convert he₅ using 1 <;> ring

end
end AffineElliott
end
