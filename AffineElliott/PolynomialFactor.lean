module

public import AffineElliott.GridMax
public import AffineElliott.ProfileTransfer

/-! # The local polynomial statistic and its two factors -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k d q : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {K : ℝ}
    {X : ℕ → ℝ} {t : ℕ → Fin k → ℝ} {u m : ℕ → ℕ} {U : ℕ → ℕ → ℂ}

theorem polynomial_low (ha : Forms a b) (hq : 0 < q)
    (hU : ∀ᶠ i in atTop, Weight q (U i))
    (hX : Tendsto X atTop atTop) (hm : Tendsto m atTop atTop)
    (hu : ∀ᶠ i in atTop, X i ≤ u i)
    (hb : ∀ᶠ i in atTop, localFrequency (beta a b) (t i) (X i) (m i) (d+1) ≤ K) :
    Tendsto (fun i =>
      blockMax d (phaseRow (U i) (logPhase a b (t i))) (u i) (m i) -
      residueMax d q (U i) * logMax d a b (t i) (u i) (m i)) atTop (𝓝 0) := by
  obtain ⟨p,hp⟩ := log_adjustment ha hX hu (hb.mono fun _ h => h.trans (le_abs_self K))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh := mesh_both d hq (mul_nonneg (slopeCost_nonneg (beta a b) d) (abs_nonneg K))
    (show 0 < ε/3 by positivity)
  filter_upwards [hU,hp,hm.eventually hh,hm.eventually_gt_atTop 0] with i hi ht he hm'
  let f := phaseRow (U i) (logPhase a b (t i))
  let F := logUnit a b (t i) (u i) (m i)
  let r : RealTest d := ⟨p i,ht.1⟩
  let v : RealTest d := ⟨_,rescalePoly_degree ht.1 (u i) (m i)⟩
  have hF : UnitAmplitude F := logUnit_bound _ _ _ _ _
  have h := he (U i) hi (unitTwist F v.poly) (hF.twist _) ht.2
    (polyTwist f r.poly) (u i) (log_grid _ _ _ _ _)
  rw [blockMax_twist hm' _ r,unitMax_twist hF v] at h
  rw [Real.dist_eq,sub_zero]
  exact h.trans_lt (by linarith)

def polynomialTest (a : Fin k → ℕ) (b : Fin k → ℤ) (d : ℕ) : BlockTest a b d where
  K := 3
  D := 1
  Kpos := by norm_num
  value := blockMax d
  residue := residueMax d
  realValue := logMax d a b
  bound := fun hm hf => by
    rw [abs_of_nonneg (blockMax_nonneg _ _ _ _)]
    exact blockMax_le hm hf _ _
  control := fun hm _ => by
    rw [abs_of_nonneg (blockMax_nonneg _ _ _ _)]
    exact blockMax_control hm _ _ _
  change := fun hm _ _ => blockMax_change hm _ _ _ _
  residue_bound := fun hq hu => by
    rw [abs_of_nonneg (residueMax_nonneg _ _ _)]
    exact residueMax_le hq hu _
  residue_scale := fun _ _ c _ => by rw [pow_one,residueMax_scale]
  real_bound := fun ha {_} hu t m => logMax_control ha hu t m d
  low := fun ha {_ _ _ _ _ _ _} hq hU hX hm hu hb => polynomial_low ha hq hU hX hm hu hb

/-- Polynomial maximum of a dyadic sample. -/
def sampleMax (d : ℕ) (f : ℕ → ℂ) (n : ℕ) :=
  blockMax d f ⌈(n:ℝ)⌉₊ (dyadSize (n:ℝ))

theorem sampleMax_periodic (hq : 0 < q) {U : ℕ → ℂ} (hu : Weight q U) (d : ℕ) :
    Tendsto (sampleMax d U) atTop (𝓝 (residueMax d q U)) := by
  have h₁ : unitMax d (fun _ => 1) = 1 := by
    refine le_antisymm (unitMax_le constant_unit d) ?_
    have h := le_unitMax constant_unit (⟨0,by simp⟩ : RealTest d)
    simpa [unitTwist,turn_zero,unitIntegral] using h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hm := dyadSize_top.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hh := mesh_both d hq le_rfl (show 0 < ε/3 by positivity) (L:=0)
  filter_upwards [hm.eventually hh] with n hn
  have e := hn U hu _ constant_unit (by intro x _ y _; simp) U ⌈(n:ℝ)⌉₊
    (fun j _ => (mul_one _).symm)
  rw [h₁,mul_one] at e
  rw [Real.dist_eq]
  exact e.trans_lt (by linarith)

end
end AffineElliott
end
