module

public import AffineElliott.GridDetection
public import AffineElliott.CriticalBlocks

/-! # Two-scale proof of independent polynomial optimization -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {d q m u : ℕ} {U f : ℕ → ℂ} {F : ℝ → ℂ} {K L δ : ℝ}

theorem mesh_uniform (hq : 0 < q) (K : ℝ) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ U : ℕ → ℂ, Weight q U →
      ∀ F : ℝ → ℂ, UnitAmplitude F → UnitLipschitz K F → ∀ u : ℕ,
        |‖gridAvg U u m F‖ - ‖cycle q U‖ * ‖unitIntegral F‖| ≤ δ := by
  by_contra hn
  obtain ⟨m,hm,h⟩ := counterseq hn
  push Not at h
  choose U hU F hf hl u hu using h
  have ht := grid_average hq (Eventually.of_forall hU) hm
    (regular_lip (Eventually.of_forall hf) (Eventually.of_forall hl)) u
  obtain ⟨i,hi⟩ := ((tendsto_zero_iff_norm_tendsto_zero.mp ht).eventually (gt_mem_nhds hδ)).exists
  have hh := hu i
  rw [← norm_mul] at hh
  exact (hh.trans_le (abs_norm_sub_norm_le _ _)).not_ge hi.le

/-- A single threshold for the entire family in both directions. -/
theorem mesh_both (d : ℕ) (hq : 0 < q) (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ U : ℕ → ℂ, Weight q U →
      ∀ F : ℝ → ℂ, UnitAmplitude F → UnitLipschitz L F →
      ∀ (f : ℕ → ℂ) (u : ℕ), OnGrid f U u m F →
      |blockMax d f u m - residueMax d q U * unitMax d F| ≤ 2*δ := by
  obtain ⟨Q,hQ,K,_,hd⟩ := mesh_detection d hq hL hδ
  have hM := mesh_uniform (Nat.mul_pos hq hQ) K hδ
  filter_upwards [hd,hM,eventually_gt_atTop 0] with m hd' hm' hm U hu F hf hl f u h
  have h₁ := blockMax_nonneg d f u m
  have h₂ := residueMax_nonneg d q U
  have h₃ := unitMax_nonneg d F
  rw [abs_sub_le_iff,sub_le_iff_le_add,sub_le_iff_le_add]
  constructor
  · apply ciSup_le
    intro p
    by_cases hp : δ ≤ ‖blockAvg (polyTwist f p.poly) u m‖
    · obtain ⟨R,v,rfl,hv,eq⟩ := hd' U hu F hf hl f u h p hp
      have hh := (abs_sub_le_iff.mp (hm' _ (R.weight hu)
        (unitTwist F v.poly) (hf.twist _) hv u)).1
      rw [eq]
      exact (sub_le_iff_le_add.mp hh).trans (add_le_add (by linarith)
        (mul_le_mul (le_residueMax hq hu R) (le_unitMax hf v) (norm_nonneg _) h₂))
    exact (le_of_not_ge hp).trans (by linarith [mul_nonneg h₂ h₃])
  rw [residueMax,Real.iSup_mul_of_nonneg h₃]
  apply ciSup_le
  intro R
  rw [unitMax,Real.mul_iSup_of_nonneg (norm_nonneg _)]
  apply ciSup_le
  intro v
  apply le_of_tendsto (mesh_pair_limit hq hu hf hl u R v)
  filter_upwards [hd,hM] with n hd'' hn
  obtain ⟨g,hg⟩ := onGrid_exists U u n F
  obtain ⟨p,ep⟩ := pair_eval hg R v
  rw [← ep]
  by_cases hp : δ ≤ ‖blockAvg (polyTwist g p.poly) u n‖
  · obtain ⟨S,w,rfl,hw,eq⟩ := hd'' U hu F hf hl g u hg p hp
    rw [eq]
    have fee (r : ℕ) (hr : ∀ V : ℕ → ℂ, Weight (q*S.q) V →
        ∀ G : ℝ → ℂ, UnitAmplitude G → UnitLipschitz K G → ∀ t : ℕ,
        |‖gridAvg V t r G‖ - ‖cycle (q*S.q) V‖ * ‖unitIntegral G‖| ≤ δ) :=
      abs_sub_le_iff.mp (hr _ (S.weight hu) (unitTwist F w.poly) (hf.twist _) hw u)
    linarith only [(fee n hn).1,(fee m hm').2,mesh_pair_le h hm S w]
  exact (le_of_not_ge hp).trans (by linarith)

end
end AffineElliott
end
