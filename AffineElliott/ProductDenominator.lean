module

public import AffineElliott.ProductCoordinates
public import Chowla.StepDrop.Outer

/-! # An explicit denominator for a product on the realified Lie algebra -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Slicing
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup Module LastBlock
open scoped TensorProduct
variable {s d a u n : ℕ} {p : ℝ} {ι : Type*} [Fintype ι]

theorem height_prod {f : ι → ℕ} (hp : 1 ≤ p) (hd : Fintype.card ι ≤ d)
    (hf : ∀ i, Height p a (f i)) : Height p (d*a) (∏ i, f i) := by
  unfold Height
  rw [Nat.cast_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hf i)).trans ?_
  rw [prod_const,card_univ,←exp_natCast_mul,Nat.cast_mul,mul_assoc,exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)

def denomDegree (s d : ℕ) := d * ((s+1)*(2*d+1)^s * bchDegree s d 2)

theorem denom_bound {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (e : Basis ι ℚ L) (hp : 1 ≤ p) (hd : Fintype.card ι ≤ d)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) ⌈exp p⌉₊) (s : ℕ) :
    Height p (denomDegree s d) (bchCoordinateDenominator e s) := by
  unfold bchCoordinateDenominator polynomialFamilyDenominator denomDegree
  apply height_prod hp hd
  intro i
  let P := bchCoordinatePolynomial (lieStructureConstants e) s i
  have hn : Fintype.card P.support ≤ (s+1)*(2*d+1)^s := by
    rw [Fintype.card_coe]
    apply (polynomial_support_card_le P (bchCoordinatePolynomial_totalDegree _ s i)).trans
    rw [Fintype.card_prod,Fintype.card_fin]
    gcongr
  have h₁ := bchCoordinatePolynomial_height _ hc s i
  exact (((Height.ceil hp).bch hp hd s).pow (zero_le_one.trans hp) hn).shrink
    (arrayDenominator_le (fun m : P.support => P.coeff m.val) (fun m => (h₁ m.val).2))

def multDev (s d : ℕ) := denomDegree s d + s*2

theorem grid_cost {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (e : Basis ι ℚ L) (hp : 1 ≤ p) (hd : Fintype.card ι ≤ d)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) ⌈exp p⌉₊)
    (hn : LieModule.lowerCentralSeries ℚ L L s = ⊥) {q : ℕ}
    (hq : 0 < q) (hB : Height p 2 q) :
    ∃ m : ℕ, 0 < m ∧ Height p (multDev s d) m ∧
      ∀ x y : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hn),
      (e.baseChange ℝ).equivFun x.coord ∈ realDenominatorGrid q →
      (e.baseChange ℝ).equivFun y.coord ∈ realDenominatorGrid q →
      (e.baseChange ℝ).equivFun (x*y).coord ∈ realDenominatorGrid m := by
  refine ⟨bchCoordinateDenominator e s * q^s,
    Nat.mul_pos (bchCoordinateDenominator_pos e s) (pow_pos hq _),
    (denom_bound e hp hd hc s).mul (hB.pow (zero_le_one.trans hp) (le_refl s)),?_⟩
  exact realification_grid_mul (hnil:=hn) e q _ hq
    (fun x y => lieBCH_mem_denominatorGrid e s q x.coord y.coord)

end Slicing

end
end AffineElliott
end
