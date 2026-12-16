module

public import AffineElliott.SubgroupCriterion

/-! # Terminal estimate with a power saving at fixed degree and dimension -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Terminal ErdosGRH
variable {a b B C : ℝ} {X Z : ℕ → ℝ} {σ : ℕ → Signal} {E : ℝ}

/-- Power-size complexity and a power saving, uniformly over the actual half-open
windows and all the varying noncommutative niltests of the given degree and dimension. -/
theorem terminal_power (hGRH : DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
      maximal ⟨σ i,Z i,P,Q,h,S,j⟩ s m (log ((P:ℝ)^η)) ≤ 1/(P:ℝ)^η :=
  terminal_power_of_pairs hGRH hs hn ha hb hB hC j s m fixed_pairs

end LastBlock

end
end AffineElliott
end
