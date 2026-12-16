module

public import AffineElliott.LieHeights

/-! # Two-sided lattice control in a rational subalgebra -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open OAI.Erdos3
variable {p : ℝ} {a b c d h k n r : ℕ}

open Module
variable {m l u t : ℕ}
theorem preimage_grid {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (D : Matrix ι κ ℚ) (hli : LinearIndependent ℚ D.col)
    (hpos : 1 ≤ h) (hlpos : 0 < l) (hD : ∀ i j, RationalHeightLE (D i j) h)
    (Γ : Set (ι → ℚ)) (hinner : scaledIntegerGrid l ⊆ Γ) (houter : Γ ⊆ denominatorGrid l)
    (hp : 1 ≤ p) (hn : Fintype.card ι ≤ d) (hm : Fintype.card κ ≤ d)
    (hh : Height p a h) (hl : Height p b l) :
    ∃ L : ℕ, 0 < L ∧ Height p (gridDegree d a b) L ∧
      scaledIntegerGrid L ⊆ D.mulVec ⁻¹' Γ ∧ D.mulVec ⁻¹' Γ ⊆ denominatorGrid L := by
  obtain ⟨S,hDS,hS⟩ := exists_bounded_rational_left_inverse D hli hpos hD
  have hp' := zero_le_one.trans hp
  refine ⟨l * (matrixDenominator D * matrixDenominator S),
    Nat.mul_pos hlpos (Nat.mul_pos (matrixDenominator_pos D) (matrixDenominator_pos S)),
    hl.mul ?_, rational_preimage_grid_transport D S hDS l Γ hinner houter⟩
  have hc := Nat.mul_le_mul (matrixDenominator_le D hD) (matrixDenominator_le S hS)
  exact ((hh.pow hp' (Nat.mul_le_mul hn hm)).mul
    ((hh.solve hp hm).pow hp' (Nat.mul_le_mul hm hn))).shrink hc


end LastBlock

end
end AffineElliott
end
