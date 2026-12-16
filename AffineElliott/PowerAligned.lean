module

public import AffineElliott.FixedAlternatives
public import Chowla.Forbidden.Aligned

/-! # A polynomial cofactor bound from a missing projection -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Terminal Chowla.Direct Chowla.StepDrop Chowla.Pair
open Chowla.PrimeTwist.Spectrum Chowla.Forbidden
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Module
open scoped TensorProduct
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff
variable {s d : ℕ} {G : Geometry s d} {p : ℝ}

def alignLoss (s d : ℕ) : ℝ :=
  (1+d*(formDegree d:ℝ)) + ((terms s:ℝ)+d+1+formDegree d)

theorem align_min (s d : ℕ) : 1+(formDegree d:ℝ) ≤ alignLoss s d := by
  unfold alignLoss
  linarith [Nat.cast_nonneg (α:=ℝ) (terms s), Nat.cast_nonneg (α:=ℝ) d,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg (α:=ℝ) (formDegree d))]

theorem align_budget {M : ℝ} (s : ℕ) (hp : 1 ≤ p)
    (hm : M ≤ exp p * exp (d*((formDegree d:ℝ)*p))) :
    M ≤ exp (alignLoss s d*p) ∧
    M * (terms s * (d*(exp p * exp ((formDegree d:ℝ)*p)))) ≤ exp (alignLoss s d*p) := by
  have ht : (terms s:ℝ) ≤ exp ((terms s:ℝ)*p) := Height.bound hp le_rfl
  have hd : (d:ℝ) ≤ exp ((d:ℝ)*p) := Height.bound hp le_rfl
  constructor
  · refine hm.trans ?_
    rw [←exp_add,exp_le_exp]
    unfold alignLoss
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (terms s)) (zero_le_one.trans hp),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (zero_le_one.trans hp),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (formDegree d)) (zero_le_one.trans hp)]
  · apply le_trans (mul_le_mul hm (mul_le_mul ht
      (mul_le_mul_of_nonneg_right hd (by positivity)) (by positivity) (by positivity))
      (by positivity) (by positivity))
    simp only [←exp_add,exp_le_exp,alignLoss]
    exact le_of_eq (by ring)

theorem fixed_aligned {u h b q : ℕ} {Q : ℝ}
    {i : Bool} {T : Nil G} {χ : G.L →ₗ[ℚ] ℚ}
    {K : LieSubalgebra ℚ (Bool → G.L)} {g : JointPath G}
    (hs : 1 ≤ s) (hp : 1 ≤ p) (hQ : 0 < Q) (hq : Q ≤ (q:ℝ)) (hh : 0 < h)
    (hb : u ≤ q*b) (hu : q*b < u+h) (hχ : Subdirect.Horizontal χ)
    (hr : ∀ j, rationalLogHeight (χ (G.model.basis j)) ≤ (formDegree d:ℝ)*p)
    (hk : Kills K i χ)
    (hS : Split (square G) g K (MarkedGraph.width h Q) p) (ha : Aligned G g i b q T) :
    Cofactor s (orbit χ T) u h (exp (alignLoss s d*p)) Q q := by
  obtain ⟨E,B,V,m,he,hE,hm,hm',hV,hB⟩ := hS
  obtain ⟨V',hV',hv⟩ := translate_grid hV b i χ
  obtain ⟨D,hD⟩ := value_grid i χ hm hV'
  let M := m * arrayDenominator (fun j => χ (G.model.basis j))
  have hM : 0 < M := Nat.mul_pos hm (arrayDenominator_pos _)
  have hM' : (M:ℝ) ≤ exp p * exp (d*((formDegree d:ℝ)*p)) := by
    dsimp only [M]
    rw [Nat.cast_mul]
    exact mul_le_mul hm' (denominator G.model.basis χ hr) (Nat.cast_nonneg _) (exp_nonneg _)
  have hL := align_budget s hp hM'
  have hw : 0 < MarkedGraph.width h Q := by unfold MarkedGraph.width; positivity
  refine ⟨D,M,hM,hL.1,?_⟩
  intro t ht'
  have ha' := decomposition hs hχ hk he hB ha t
  change |(M:ℝ) * orbit χ T ((q:ℝ)*t) - rightEval s D t| ≤ _
  have hD' : rightEval s D t = (M:ℝ)*value i χ V' t := (hD t).symm
  rw [ha',hv t,hD',mul_add,add_sub_cancel_right,abs_mul,abs_of_pos (Nat.cast_pos.mpr hM)]
  have he' := value_slow i hw hr hE (doubled hQ hq hb hu ht')
  exact (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _)).trans hL.2

end LastBlock

end
end AffineElliott
end
