module

public import AffineElliott.IndependentJoint
public import AffineElliott.WeakInverse

/-! # A large phase realization with a deterministic distance bound -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M W : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {I : Finset ℕ}
  {w : ℕ → ℂ} {s : Fin k → GeneralSite} {X α δ : ℝ}

theorem choose_cap (k C : ℕ) (hC : 0 < C) {L : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    ∃ W : ℕ, 0 < W ∧ 1/(W:ℝ) ≤ δ/C/2 ∧ ∀ (X : ℝ), 0 ≤ X → ∀ N : ℕ, (N:ℝ) ≤ C * X →
      k * (L * N / (W:ℝ)) ≤ δ * X := by
  have hc : (0:ℝ) < C := by positivity
  have h₁ : 0 < δ / C / 2 := by positivity
  obtain ⟨W,hw⟩ := exists_nat_gt (max (1/(δ/C/2)) (k*L*C/δ))
  have hw' := (le_max_left _ _).trans_lt hw
  have hp : 0 < (W:ℝ) := lt_trans (by positivity) hw'
  refine ⟨W,Nat.cast_pos.mp hp,?_,fun X hx N hn => ?_⟩
  · rw [div_le_iff₀ hp,mul_comm]
    exact (div_lt_iff₀ h₁).mp hw' |>.le
  have h₂ := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hw)
  rw [← mul_div_assoc,div_le_iff₀ hp]
  calc
    _ ≤ k * (L * (C * X)) := by gcongr
    _ = k * L * C * X := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h₂.le hx).trans_eq (by ring)

theorem joint_deficit (ha : Forms a b) (hα : 0 < α) (hW : 0 < W)
    (hδ : 0 < δ) (he : 1/(W:ℝ) ≤ δ/formSize a b/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ s : Fin k → GeneralSite,
    (∀ j, (s j).admissible X α) → ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale X I →
    δ * X ≤ ‖joint a b (fun j => (s j).value) w I‖ → ∀ j, deficit (s j).f (s j).cutoff ≤ C := by
  have hc : 0 < (formSize a b:ℝ) := Nat.cast_pos.mpr (formSize_pos _ _)
  obtain ⟨C,hC,h⟩ := deficit_prefix (by positivity) hW he
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (formSize a b:ℝ),
    (tendsto_exp_atTop.comp (log_power_grows hα)).eventually_ge_atTop W]
    with X hd hx hu s hs w hw I hi hl j
  obtain ⟨hn,hn'⟩ := form_scale_floor ha hx
  apply hd _ hn _ (le_trans hu (hs j).1) (hs j).2 _ _ (s j).mult (s j).bounded
  apply le_trans _ (hl.trans (joint_single_bound ha hw (lin_in_scale ha hx hi) s j))
  exact (mul_le_mul_of_nonneg_left hn' (div_pos hδ hc).le).trans_eq (by field_simp)

theorem large_realization (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hδ : 0 < δ) :
    ∃ W : ℕ, 0 < W ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ s : Fin k → GeneralSite,
    (∀ j, (s j).admissible X α) → ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale X I →
    δ * X ≤ ‖joint a b (fun j => (s j).value) w I‖ →
    ∃ r : PhaseInstance a b (M * smallPeriod W) α (δ/2) X, ∀ j,
      (r.site j).cutoff = (s j).cutoff ∧ distSq (r.site j).f (s j).f (s j).cutoff ≤ C := by
  obtain ⟨W,hW,he,hb⟩ := choose_cap k _ (formSize_pos a b) (by norm_num : (0:ℝ) < 4) (half_pos hδ)
  have h₁ := he.trans (by gcongr; linarith : δ/2/formSize a b/2 ≤ δ/formSize a b/2)
  obtain ⟨C,hC,h⟩ := joint_deficit (M:=M) ha hα hW hδ h₁
  refine ⟨W,hW,2*C+lowLoss W,add_nonneg (by positivity) (lowLoss_nonneg W),?_⟩
  filter_upwards [h,eventually_ge_atTop (formSize a b:ℝ),
    (tendsto_exp_atTop.comp (log_power_grows hα)).eventually_ge_atTop W]
    with X hd hx hu s hs w hw I hi hl
  let F (j : Fin k) (σ : PrimeSigns X) := ((s j).realize W σ).value
  let v := enlargedWeight a b M W w s
  let N := ⌊formSize a b * X⌋₊
  let A (σ : Fin k → PrimeSigns X) := joint a b (fun j => F j (σ j)) v I
  have hg := joint_to_avg (G:=fun j => (s j).value) (F:=F) (W:=W)
    ha hw hM (lin_in_scale ha hx hi) s (fun j n _ => (s j).bound n)
      (fun j σ n _ => ((s j).realize W σ).bound n)
      (fun j => (s j).total_error hW (hu.trans (hs j).1) (hs j).2 N)
  have hh := hg.trans (hb X ((Nat.cast_nonneg _).trans hx) N (form_scale_floor ha hx).2)
  obtain ⟨σ,hσ⟩ := finiteAvg_large A
  have h₂ : δ/2*X ≤ ‖A σ‖ := by
    apply le_trans _ hσ
    linarith only [hl,hh,norm_sub_norm_le (joint a b (fun j => (s j).value) w I) (finiteAvg A)]
  refine ⟨⟨fun j => (s j).realize W (σ j),hs,I,hi,v,enlarged_disk hw a b W s,h₂⟩,
    fun j => ⟨rfl,?_⟩⟩
  exact (signed_close (s j).mult (hs j).2 W (σ j)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hd s hs w hw I hi hl j) (by norm_num)) le_rfl)

end
end AffineElliott
end
