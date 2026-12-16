module

public import AffineElliott.LinearCriterion

/-! # From the subgroup criterion to comparison on every correlated pair -/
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

/-- The comparison costs 96 times the exponent for a single biased trajectory
in the product dimension. All coefficients in this statement multiply p. -/
theorem pair_of_criterion {c : ℝ} (hc : 1 ≤ c) (h : LinearCriterion s (2*d) c) :
    PairRate s d (96*c) := by
  rw [←card_pair d] at h
  intro G x Q h₀ u v N p q A D f g ho _ hf hg hva hvd hx hQ hq _ _ _ hH he
  obtain ⟨w,_,_,hw⟩ := ho
  let r := 16*x
  let R := 6*r
  let H := width h₀ Q
  let δ := 1/(exp x)^16
  have hr : 2 ≤ r := by unfold r; linarith
  have hx' : x ≤ r := by unfold r; linarith
  have hR : 4*r ≤ R := by unfold R; linarith
  have hR₁ : 1 ≤ R := by linarith
  have hcost' : c*R ≤ 96*c*x := by unfold R r; exact le_of_eq (by ring)
  have hH' : exp (c*R) ≤ H := (exp_le_exp.mpr hcost').trans hH
  have hH₁ : 1 ≤ H := (one_le_exp_iff.mpr (by positivity)).trans hH'
  have hH₀ := zero_lt_one.trans_le hH₁
  have hδ : exp (-r) ≤ δ := by
    unfold r δ
    rw [exp_neg,one_div,←exp_natCast_mul,Nat.cast_ofNat]
  have hδ₀ : 0 < δ := (exp_pos _).trans_le hδ
  have hf := hf.mono hx'
  have hg := hg.mono hx'
  obtain ⟨b,m,n,h₁,h₂,h₃,h₄,hm,hm',hn,hn',hs⟩ :=
    cofactor (A := sample A) (D := sample D) (r := r) (u := u) (v := v)
      hf.data hg.data hQ hq hH₁ (mul_pos hδ₀ hH₀) he
  have hb (i : ℕ) : ‖pair (sample A) (sample D) p q (b+m*i)‖ ≤ 1 := by
    rw [MarkedGraph.pair,norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sample_bound A hf.norm _)).trans
      (sample_bound D hg.norm _)
  obtain ⟨hmR,hnL,hnR,hbias⟩ := density (by linarith : 1 ≤ r) hR hδ hH₀ hm' hn hn' hb hs
  let A' := StepDrop.restrict G.model A (↑(q*b)) q
  let D' := StepDrop.restrict G.model D (↑(p*b)) p
  obtain ⟨T,view,hT,hview,hobs,hev,horb⟩ := paired_product G A' D' hr
    hf.complexity hg.complexity hf.norm hg.norm
  have hB : Bias (doubled G).model T 0 m n R := by
    have heq (i : ℕ) : T.eval (fun _ => (0:ℤ)+m*i) =
        pair (sample A) (sample D) p q (b+m*i) := by
      rw [hev,zero_add,← Nat.cast_mul]
      unfold A' D'
      rw [sample_progression,sample_progression]
      rfl
    unfold Bias
    simp_rw [heq]
    exact hbias
  obtain ⟨W,hW⟩ := adapted (fun _ : Bool => G.model) (fun _ => w) (fun _ => hw)
  obtain ⟨K,hK,hAvoid,hS⟩ := h (doubled G).model W hW T m n R H hR₁ hT hH'
    hm hmR hnL hnR hB
  let y := traj (doubled G).model T
  have hL : Aligned G y false b q A := path_aligned (G:=G) y false A b q (horb false)
  have hU : Aligned G y true b p D := path_aligned (G:=G) y true D b p (horb true)
  have hr' : Factored G h₀ u v p q A D H (96*c*x) :=
    ⟨b,h₁,h₂,h₃,h₄,K,T,view,hK.mono _ hcost',hAvoid,hS.mono _ hH₀ hcost',hL,hU,
    hview,hobs,R,m,n,(le_mul_of_one_le_left (zero_le_one.trans hR₁) hc).trans hcost',
    hT,hm,hmR,hnL,hnR,hB⟩

  exact hr'.compared (twist_of_center hva) (twist_of_center hvd)

def FixedSubgroups : Prop :=
  ∀ s d : ℕ, 2 ≤ s → 3 ≤ d → ∃ c : ℝ, 1 ≤ c ∧ LinearCriterion s (2*d) c

theorem pairs_of_subgroups (h : FixedSubgroups) : FixedPairs := by
  intro s d hs hd
  obtain ⟨c,hc,h⟩ := h s d hs hd
  exact ⟨96*c,by linarith,pair_of_criterion hc h⟩

end LastBlock

end
end AffineElliott
end
