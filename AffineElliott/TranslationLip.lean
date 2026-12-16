module

public import AffineElliott.ProductCoordinates
public import AffineElliott.FixedSubalgebra

/-! # Cost of translating the observable along a horizontal line -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Module OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal
variable {s d a : ℕ} {p : ℝ}

open OAI.Erdos3.RationalFilteredNilmanifold
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {D : RationalFilteredNilmanifold L s d}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

def linearDegree (d a : ℕ) := (d+d+1)+(1+a)

theorem coordinate_lip {e : ℕ} {B : ℝ≥0} (hp : 1 ≤ p) (he : e ≤ d)
    (hb : (B:ℝ) ≤ exp ((a:ℝ)*p)) :
    (coordinateLipschitzBound d e B : ℝ) ≤ exp ((linearDegree d a:ℝ)*p) := by
  have ht : (d:ℝ)+e+1 ≤ exp (((d+d+1:ℕ):ℝ)*p) := by
    simpa [Height] using (Height.bound hp (show d+e+1 ≤ d+d+1 by omega) :
      ((d+e+1:ℕ):ℝ) ≤ exp (((d+d+1:ℕ):ℝ)*p))
  have h₂ : 2 ≤ exp p := by linarith [Real.add_one_le_exp p]
  have hB : (B:ℝ)+1 ≤ exp (((1+a:ℕ):ℝ)*p) := by
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add]
    have h : 1 ≤ exp ((a:ℝ)*p) := one_le_exp (by positivity)
    linarith [mul_le_mul_of_nonneg_right h₂ (exp_pos ((a:ℝ)*p)).le]
  unfold linearDegree
  rw [Nat.cast_add,add_mul,exp_add]
  simpa [coordinateLipschitzBound] using mul_le_mul ht hB (by positivity) (exp_pos _).le

def leftDegree (s d a : ℕ) := linearDegree d (bchProductDegree s d (bchProductDegree s d a))

theorem left_lip (hp : 1 ≤ p) (hD : D.GeometryComplexityLE p)
    (g : D.RealGroup)
    (hg : ∀ i, |(D.basis.baseChange ℝ).repr g.coord i| ≤ exp ((a:ℝ)*p)) :
    letI := D.metricSpace
    ∃ C : ℝ≥0, (C:ℝ) ≤ exp ((leftDegree s d a:ℝ)*p) ∧ LipschitzWith C (fun x : D.Space => g • x) := by
  classical
  let e := D.basis.baseChange ℝ
  let c := lieStructureConstants D.basis
  let b := bchProductDegree s d a
  let B : ℝ≥0 := ⟨exp ((bchProductDegree s d b:ℝ)*p),(exp_pos _).le⟩
  have hstr (i j k : Fin d) : algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i,e j⁆ k :=
    (realLieBasis_structure D.basis i j k).symm
  have hc (i j k : Fin d) : RationalHeightLE (c i j k) ⌈exp p⌉₊ :=
    rationalHeightLE_ceil_exp (hD.2.2.1 i j k)
  have hprod := @bch_product s d a p _ _ _ _ _ e c hstr hc
    D.filtration.realification.lowerCentralSeries_eq_bot hp
  have hB (i k : Fin d) : |e.repr (g * (⟨e i⟩ : D.RealGroup) * g⁻¹).coord k| ≤ (B:ℝ) := by
    refine bch_product (a:=b) e c hstr hc _ hp _ _ (hprod _ _ hg ?_) ?_ k
    · intro j
      change |e.repr (e i) j| ≤ _
      rw [Basis.repr_self_apply]
      split <;> simp [one_le_exp (show 0 ≤ (a:ℝ)*p by positivity),(exp_pos _).le]
    · intro j
      rw [coord_inv,map_neg,Finsupp.neg_apply,abs_neg]
      exact (hg j).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (by unfold b bchProductDegree;omega)) (zero_le_one.trans hp)))
  refine ⟨coordinateLipschitzBound d d B,coordinate_lip hp le_rfl (le_refl _),?_⟩
  have h := quotientMetricSpace_lipschitz_left e D.realLattice D.realLattice_closed_discrete.1
    g (lipschitz_mul_left_of_basis_bound e g B hB)
  simp only [Fintype.card_fin] at h
  exact h

end LastBlock

end
end AffineElliott
end
