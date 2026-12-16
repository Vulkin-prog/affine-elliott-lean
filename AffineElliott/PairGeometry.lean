module

public import AffineElliott.PowerProjection
public import Chowla.Vertical.Combination

/-! # The square geometry and its two Lipschitz projections -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Direct Chowla.Terminal Chowla.StepDrop Chowla.Pair
open Chowla.Levels Chowla.MarkedGraph
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open scoped TensorProduct NNReal BigOperators
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff
variable {s d : ℕ} {p r : ℝ} {G : Geometry s d}

theorem twist_of_center {A : Nil G} (h : FH.CenterMode G A) : VerticalTest A := by
  obtain ⟨_,v,_,hv,k,hk,he⟩ := h
  have hm : Vertical.Mode G (fun _ : Fin 1 => v) (fun _ => k) A := fun _ => he
  exact hm.vertical (fun _ => hv) (i:=0) hk

theorem card_pair (d : ℕ) : Fintype.card (Σ _ : Bool, Fin d) = 2*d := by simp

theorem square_geometry (D : Bool → RationalFilteredNilmanifold G.L s d)
    (hp' : 1 ≤ p) (hD : ∀ i, (D i).GeometryComplexityLE p) :
    (RationalFilteredNilmanifold.pi D).GeometryComplexityLE (2*p) := by
  have hp := zero_le_one.trans hp'
  have hdim : (Fintype.card (Σ _ : Bool, Fin d) : ℝ) ≤ 2*p := by
    rw [card_pair,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (hD true).1 (by norm_num)
  have hgrid : ((∏ i, (D i).grid : ℕ) : ℝ) ≤ exp (2*p) := by
    rw [Fintype.prod_bool,Nat.cast_mul,two_mul,exp_add]
    exact mul_le_mul (hD true).2.1 (hD false).2.1 (by positivity) (exp_pos _).le
  have hsmall : p + 1 ≤ 2*p := by linarith
  refine ⟨hdim,hgrid,?_,?_⟩
  · intro i j k
    change rationalLogHeight (lieStructureConstants (productFinBasis D) i j k) ≤ _
    rw [productFinBasis, lieStructureConstants_reindex]
    have hh := lie_pi_structure_height (fun i => (D i).basis) (one_le_ceil_exp p)
      (fun a i j k => rationalHeightLE_ceil_exp ((hD a).2.2.1 i j k))
    exact (rationalLogHeight_le_of_height (hh _ _ _) (ceil_exp_le_exp_add_one hp)).trans hsmall
  · change ∀ (j : Fin (s + 1))
      (k : Fin (finrank ℚ ((NilpotentLieFiltration.pi (fun i => (D i).filtration)).layer (j.val + 1))))
      (l : Fin (Fintype.card (Σ _ : Bool, Fin d))),
        rationalLogHeight ((productFinBasis D).repr ((productLayerFinBasis D j k).val) l) ≤ 2*p
    intro j k l
    rw [productFinBasis, Basis.repr_reindex_apply, productLayerFinBasis, Basis.reindex_apply]
    apply le_trans _ (show p ≤ 2*p by linarith)
    exact productLayerBasis_logHeight D hp hD j _ _


def pairLip (d : ℕ) := coordinateLipschitzBound d (Fintype.card (Σ _ : Bool, Fin d)) 1

theorem pairLip_le (hp : 2 ≤ p) (hd : (d:ℝ) ≤ p) :
    (pairLip d:ℝ) ≤ exp (3*p) := by
  have h : 3 ≤ exp p := by linarith [add_one_le_exp p]
  have hh : (d:ℝ)+2*d+1 ≤ exp p*exp p := by nlinarith [add_one_le_exp p]
  unfold pairLip coordinateLipschitzBound
  rw [card_pair,show 3*p = p+p+p by ring,exp_add,exp_add]
  push_cast
  exact mul_le_mul hh (by linarith) (by norm_num) (by positivity)

end LastBlock

end
end AffineElliott
end
