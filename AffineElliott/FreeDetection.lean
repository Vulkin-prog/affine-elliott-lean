module

public import AffineElliott.FreeProjection
public import AffineElliott.GowersInverse

/-! # Bounded-step detection with one arbitrary divergent cutoff -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M d : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ}
  {v : Fin (k+1) → ℝ} {α K B R δ : ℝ} {X : ℕ → ℝ}
  {s : ℕ → Fin (k+1) → GeneralSite} {w : ℕ → ℕ → ℂ}
  {u : ℕ → ℝ} {c : ℕ → Fin k → Candidate} {e : ℕ → Fin (k+1) → Candidate}

theorem free_cap (hG : FreeAssumption k) (ha : Forms a b) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (hK : 1 ≤ K) (hX : Tendsto X atTop atTop)
    (hs : FreeSites X s α) (hw : ∀ i, Weight M (w i))
    (ht : ∀ᶠ i in atTop, SystemFit (beta a b) (s i) (e i) (X i) K)
    {W : ℕ → ℕ} (hW : Tendsto W atTop atTop)
    (hz : ∀ᶠ i in atTop, W i ≤ splitScale (X i) 1 ∧ ∀ j, (e i j).q ≤ W i) (d : ℕ) :
    CubeSmall X d (fun i n => markedRow a b (s i) (w i) n -
      capProfile a b (X i) 1 M (W i) (W i) (commonSites (X i) α (s i) (e i)) (e i) (w i) n) := by
  let S i := commonSites (X i) α (s i) (e i)
  have had : ∀ᶠ i in atTop, ∀ j, (S i j).admissible (X i) 1 :=
    (hX.eventually_gt_atTop 0).mono fun i hx => common_admissible hx α (s i) (e i)
  have hc : ∀ᶠ i in atTop, ∀ j, (e i j).inBox (X i) ((↑(k+1:ℕ):ℝ)+1) := by
    filter_upwards [hX.eventually (system_box ha hK),ht] with i hi hi'
    exact hi _ _ hi'
  have hD : 1 ≤ ((↑(k+1:ℕ):ℝ)+1) := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hg := local_periodic_model ha hM zero_lt_one le_rfl hD hX hW hW hw had hc hz
    (dyadSize_top.comp hX) 1 d
  apply (common_replacement hG ha hM hα hu hK hX hs hw ht d).chain
  apply hg.global hX (Eventually.of_forall fun _ => le_rfl) zero_le_one
  filter_upwards [had,hz,hX.eventually_gt_atTop 0,
    (tendsto_log_atTop.comp hX).eventually_ge_atTop 1] with i hi hi' hx hl n
  have h₁ := modelRow_bound (hw i) hx zero_lt_one hl hi (e i) a b n
  have h₂ := capProfile_bound (ampProduct_bound hx zero_lt_one hl hi (e i)) (hw i) hi'.2 a b (W i) n
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by norm_num))

theorem free_no_limit (hG : FreeAssumption k) (ha : Forms a b) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (hK : 1 ≤ K) (hX : Tendsto X atTop atTop)
    (hs : FreeSites X s α) (hw : ∀ i, Weight M (w i))
    (ht : ∀ᶠ i in atTop, SystemFit (beta a b) (s i) (e i) (X i) K)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hd : ∀ᶠ i in atTop, ¬Detected (X i) (L i) (markedRow a b (s i) (w i))) (d : ℕ) :
    CubeSmall X d (fun i => markedRow a b (s i) (w i)) := by
  obtain ⟨W,hW,hz,hcost⟩ := free_no_choice hG ha hM hα hu hK hX hs hw ht hL hd
  let S i := commonSites (X i) α (s i) (e i)
  let V := fun i => capProfile a b (X i) 1 M (W i) (W i) (S i) (e i) (w i)
  let U := fun i => markedRow a b (s i) (w i)
  have hV : ∀ᶠ i in atTop, ‖ampProduct (X i) 1 (S i) (e i)‖ ≤ 1 ∧ ∀ n, ‖V i n‖ ≤ 1 := by
    filter_upwards [hz,hX.eventually_gt_atTop 0,
      (tendsto_log_atTop.comp hX).eventually_ge_atTop 1] with i hi' hx hl
    have hh := ampProduct_bound hx zero_lt_one hl (common_admissible hx α (s i) (e i)) (e i)
    exact ⟨hh,capProfile_bound hh (hw i) hi'.2 _ _ _⟩
  have hgv := free_cap hG ha hM hα hu hK hX hs hw ht hW hz d
  unfold CubeSmall at hgv ⊢
  have h₁ : Tendsto (fun i => 1/((W i:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hW
  have h₂ := h₁.add ((capBandCost_zero a b hW hW).const_mul 2)
  rw [mul_zero,add_zero] at h₂
  obtain ⟨R,hR⟩ := eventually_atTop.mp (roots_eventually ha)
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hη : 0 < δ/3 := by positivity
  filter_upwards [hgv.eventually_le_const hη, h₂.eventually_le_const (signalCost_pos d hη),
    hV,hz,hcost,hW.eventually_ge_atTop M,hW.eventually_ge_atTop R,hX.eventually_ge_atTop 4,
    hX.eventually_ge_atTop (formSize a b)] with i hi hi' hvi hzi hei hm hr hx hx'
  have hx₀ : 0 < X i := by linarith
  have hh : globalGowers (d+1) (V i) (X i) ≤ δ/3 := by
    apply globalGowers_from_mass hx hvi.2 hη
    apply (cap_profile_mass ha hM (hw i) hx' hvi.1 hm hzi.1 hzi.2
      (fun _ h => hR _ (hr.trans h.le)) (W i) d).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((add_le_add hei le_rfl).trans hi') hx₀.le)
    unfold capTestCost
    rw [add_mul,add_mul,div_mul_cancel₀ _ hx₀.ne']
    exact le_of_eq (by ring)
  have he' := blockGowers_add d (fun n => U i n - V i n) (V i) ⌈X i⌉₊ (dyadSize (X i))
  simp only [sub_add_cancel] at he'
  rw [dist_zero_right,Real.norm_of_nonneg (show 0 ≤ globalGowers (d+1) (U i) (X i) from
    blockGowers_nonneg _ _ _ _)]
  exact lt_of_le_of_lt (he'.trans (add_le_add hi hh)) (by linarith)

theorem free_gowers (hG : FreeAssumption k) (ha : Forms a b) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (d : ℕ) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (x : ℝ) (s : Fin (k+1) → GeneralSite),
      FreeRange s x α K → ∀ w, Weight M w → δ ≤ globalGowers (d+1) (markedRow a b s w) x →
      (∃ c : Fin (k+1) → Candidate, SystemFit (beta a b) s c x K) ∧
        Detected x K (markedRow a b s w) := by
  obtain ⟨B,hB,hi⟩ := free_inverse hG ha hM hα hu d hδ
  let L (i : ℕ) := max B (i:ℝ)
  have hb (i) : B ≤ L i := le_max_left _ _
  have hL : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right ..) tendsto_natCast_atTop_atTop
  by_contra hfail
  have bad (i : ℕ) : ∃ (x : ℝ) (s : Fin (k+1) → GeneralSite), FreeRange s x α (L i) ∧
      ∃ w, Weight M w ∧ δ ≤ globalGowers (d+1) (markedRow a b s w) x ∧
        ¬Detected x (L i) (markedRow a b s w) := by
    by_contra! hn
    apply hfail
    refine ⟨L i,hB.trans (hb i),?_⟩
    intro x s hs w hw he
    obtain ⟨c,hc⟩ := hi x s (hs.lower (hb i)) w hw he
    have hx := zero_le_one.trans (hB.trans ((hb i).trans (hs.1.trans hs.2.1)))
    exact ⟨⟨c,hc.enlarge hx (hb i)⟩, hn x s hs w hw he⟩
  choose X s hs w hw hl hd using bad
  have hX := tendsto_atTop_mono (fun i => (hs i).1.trans (hs i).2.1) hL
  have hs' : FreeSites X s α := fun R => (hL.eventually_ge_atTop R).mono fun i h => (hs i).lower h
  choose e ht using fun i => hi _ _ ((hs i).lower (hb i)) _ (hw i) (hl i)
  have hn := free_no_limit hG ha hM hα hu hB hX hs' hw (Eventually.of_forall ht)
    hL (Eventually.of_forall hd) d
  obtain ⟨i,hi'⟩ := (hn.bound hδ).exists
  exact hi'.not_ge (hl i)

end
end AffineElliott
end
