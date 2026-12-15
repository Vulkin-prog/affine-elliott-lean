module

public import AffineElliott.NeighborSums

/-! # Local uniformity with arbitrarily slow neighbouring cutoffs -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ}
    {s : ℕ → Fin k → GeneralSite} {w : ℕ → ℕ → ℂ} {j : Fin k} {α : ℝ} {H : ℕ → ℕ}

theorem neighbors_separated (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hy : GrowingSites X s) (hw : ∀ i, Weight M (w i))
    (hs : ∀ᶠ i in atTop, (s i j).admissible (X i) α)
    (h : CentralStrong X (fun i => s i j)) :
    SeparatedMoments (formGap a b) X (fun i => markedRow a b (s i) (w i)) := by
  intro ι _ hi v hv e
  let g := (Fintype.equivFin (ι × Fin k)).symm
  let r := Classical.choice hi
  let l := g.symm (r,j)
  let S := fun i u => (s i (g u).2).choose (e (g u).1)
  have he : GrowingSites X S :=
    ⟨fun u => hy.1 (g u).2,hy.2.mono fun _ hi u => hi (g u).2⟩
  have eq : (fun i => S i l) = fun i => (s i j).choose (e r) := by simp [S,l]
  have hh : CentralStrong X (fun i => S i l) := eq.symm ▸ h.choose (e r)
  have hs' : ∀ᶠ i in atTop, (S i l).admissible (X i) α := by
    simpa only [S,l,Equiv.apply_symm_apply] using (show ∀ᶠ i in atTop,
      ((s i j).choose (e r)).admissible (X i) α from hs)
  have hn := neighbor_sums hGRH (spread_forms ha (formGap_spec a b) hv g) hM hα hu hX he
    (fun i => shiftWord_weight (hw i) v e) (I:=fun i => closedDyad (X i))
    ((hX.eventually_ge_atTop 0).mono fun _ hx => closedDyad_inScale hx) hs' hh
  refine hn.congr (Eventually.of_forall fun i => ?_)
  simp only [markedRow,shiftWord_joint g,S,joint,GeneralSite.choose_value]

/-- Corollary 8.5. Every other cutoff may grow arbitrarily slowly.
The tests include a maximal local word statistic and the Gowers norm. -/
theorem local_neighbors (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hy : GrowingSites X s) (hw : ∀ i, Weight M (w i))
    (hs : ∀ᶠ i in atTop, (s i j).admissible (X i) α)
    (h : CentralStrong X (fun i => s i j)) (hH : Tendsto H atTop atTop)
    (C : ℝ) (W : WordFamily) (d : ℕ) :
    Tendsto (fun i => maxTotal (X i) (H i) C (localTest W (d+1)
      (markedRow a b (s i) (w i))) / X i) atTop (𝓝 0) := by
  exact local_of_separated hX hH C W d (Nat.succ_pos _)
    (Eventually.of_forall fun i x => (markedRow_bound (hw i) _ _ x).trans (by norm_num))
    (neighbors_separated hGRH ha hM hα hu hX hy hw hs h)

theorem power_admissible {ρ : ℝ} (hρ : 0 < ρ) (hX : Tendsto X atTop atTop)
    (hy : GrowingSites X s) (hl : ∀ᶠ i in atTop, (X i)^ρ ≤ (s i j).cutoff) :
    ∀ᶠ i in atTop, (s i j).admissible (X i) (1/2) := by
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
    (tendsto_log_atTop.comp hX)
  filter_upwards [h.eventually_ge_atTop (1/ρ),hX.eventually_gt_atTop 1,hl,hy.2]
    with i he hx hi hh
  refine ⟨le_trans ?_ hi,hh j⟩
  rw [rpow_def_of_pos (by linarith : 0 < X i)]
  apply exp_le_exp.mpr
  have h₁ := log_pos hx
  have h₂ := (div_le_iff₀ hρ).mp he
  change 1 ≤ (log (X i))^(1/2:ℝ) * ρ at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂
    (rpow_nonneg h₁.le (1/2:ℝ))
  rw [mul_one,← mul_assoc,← rpow_add h₁,show (1:ℝ)/2+1/2=1 by norm_num,rpow_one] at h₃
  exact h₃

theorem fixed_neighbors (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hX : Tendsto X atTop atTop)
    (hy : GrowingSites X s) (hw : ∀ i, Weight M (w i))
    {g : ℕ → ℂ} (hg : Strong g) (hf : ∀ i, (s i j).f = g)
    {ρ : ℝ} (hρ : 0 < ρ) (hl : ∀ᶠ i in atTop, (X i)^ρ ≤ (s i j).cutoff)
    (hH : Tendsto H atTop atTop) (C : ℝ) (W : WordFamily) (d : ℕ) :
    Tendsto (fun i => maxTotal (X i) (H i) C (localTest W (d+1)
      (markedRow a b (s i) (w i))) / X i) atTop (𝓝 0) := by
  exact local_neighbors hGRH ha hM (by norm_num : (0:ℝ) < 1/2) (by norm_num) hX hy hw
    (power_admissible hρ hX hy hl) (CentralStrong.fixed hX hg hf hρ hl) hH C W d

end
end AffineElliott
end
