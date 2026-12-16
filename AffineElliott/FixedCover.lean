module

public import OAI.Combinatorics.Progressions.Nilpotent.CommonVariableDimensionNiltests
public import Mathlib.Tactic.Linarith

/-! # A polynomial bound on the integral cover in fixed dimension -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/- The geometric constructions in these fixed-dimension estimates are
adapted from OpenAI math/lean, revision 0a7d702ba75d (Apache 2.0), via
the port in OAI/Combinatorics/Progressions. See NOTICE and the comments
on the individual bounds. The variable-dimension estimates are unchanged. -/
namespace LastBlock
open OAI OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open scoped TensorProduct NNReal

/-- Use the unreduced denominator bound of IntegralGridBudget. The cubic
power counts structure constants and depends only on the dimension. -/
def coverCost (s d : ℕ) : ℝ :=
  bchIntegralDenominatorBound s + 2 * (d^3:ℕ) + (1:ℝ)

theorem coverCost_one (s d : ℕ) : 1 ≤ coverCost s d := by
  unfold coverCost
  exact le_add_of_nonneg_left (by positivity)

theorem cover_allowance {p : ℝ} (s d : ℕ) {H l : ℕ} (hp : 1 ≤ p)
    (hH : (H:ℝ) ≤ exp (p+1)) (hl : (l:ℝ) ≤ exp p) :
    ((bchIntegralDenominatorBound s * H ^ (d ^ 3) * l : ℕ) : ℝ) ≤ exp (coverCost s d * p) := by
  let K := bchIntegralDenominatorBound s
  have hK : (K:ℝ) ≤ exp K := by linarith [Real.add_one_le_exp (K:ℝ)]
  have hpow : ((H ^ (d ^ 3) : ℕ) : ℝ) ≤ exp ((d ^ 3 : ℕ) * (p+1)) := by
    rw [Nat.cast_pow, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg H) hH _
  rw [Nat.cast_mul,Nat.cast_mul]
  apply (mul_le_mul (mul_le_mul hK hpow (by positivity) (by positivity)) hl
    (by positivity) (by positivity)).trans
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,coverCost]
  change (K:ℝ) + (d^3:ℕ)*(p+1)+p ≤ ((K:ℝ)+2*(d^3:ℕ)+1)*p
  linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) K),
    mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) (d^3))]

/-- Fixed-dimensional refinement of LinearMapIntegralCover. -/
theorem fixed_cover {s d : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (D : RationalFilteredNilmanifold L s d) {p : ℝ}
    (hp : 1 ≤ p) (hD : D.GeometryComplexityLE p) :
    ∃ (B : ℕ) (Λ : Subgroup D.filtration.Group) (hB : 0 < B)
      (hin : scaledIntegerGrid B ⊆ bchSubgroupCoordinates D.basis Λ)
      (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid B),
      (B : ℝ) ≤ exp (coverCost s d * p) ∧ Λ ≤ D.lattice ∧
      bchSubgroupCoordinates D.basis Λ = scaledIntegerGrid B ∧
      (D.withLattice Λ B hB hin hout).GeometryComplexityLE (coverCost s d * p) := by
  obtain ⟨B,Λ,hB,_,hbound,hΛ,hcoords⟩ :=
    exists_integral_grid_subgroup D.basis D.filtration.lowerCentralSeries_eq_bot D.lattice
      D.grid D.grid_pos (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k)) D.inner_grid
  have hin : scaledIntegerGrid B ⊆ bchSubgroupCoordinates D.basis Λ := hcoords.symm.le
  have hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid B := by
    rw [hcoords]
    exact fun _ hx => scaledIntegerGrid_mem_denominatorGrid B B hx
  have h₀ := zero_le_one.trans hp
  have hBC : (B:ℝ) ≤ exp (coverCost s d * p) := by
    apply (Nat.cast_le.mpr hbound).trans
    simpa only [Fintype.card_fin] using
      cover_allowance s d hp (ceil_exp_le_exp_add_one h₀) hD.2.1
  exact ⟨B,Λ,hB,hin,hout,hBC,hΛ,hcoords,D.withLattice_geometry Λ B hB hin hout hD
    (le_mul_of_one_le_left h₀ (coverCost_one s d)) hBC⟩

end LastBlock

end
end AffineElliott
end
