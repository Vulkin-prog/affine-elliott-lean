module

public import AffineElliott.CapProjection

/-! # The absence of bounded-step detection forces Gowers cancellation -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M d : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α A ε B : ℝ}
    {X K : ℕ → ℝ} {s : ℕ → Fin k → GeneralSite} {c : ℕ → Fin k → Candidate}
    {w : ℕ → ℕ → ℂ}

def capTestCost (a : Fin k → ℕ) (b : Fin k → ℤ) (Y α : ℝ) (M W : ℕ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) :=
  4*(capModulus (capModulus M W W) W W : ℝ)/Y + 2*‖testFactor a b Y α M W W s c w‖

theorem no_progression_choice (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hA : 1 ≤ A)
    (he : 2*ε < fitCost α) (hX : Tendsto X atTop atTop) (hK : Tendsto K atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A ε)
    (hB : 0 ≤ B) (hq : ∀ᶠ i in atTop, ∀ j, ((c i j).q:ℝ) ≤ B)
    (ht : ∀ᶠ i in atTop, Resonance (beta a b) (fun j => (c i j).t) (X i) B)
    (hd : ∀ᶠ i in atTop, ¬Detected (X i) (K i) (markedRow a b (s i) (w i))) :
    ∃ W : ℕ → ℕ, Tendsto W atTop atTop ∧
      (∀ᶠ i in atTop, W i ≤ splitScale (X i) α ∧ ∀ j, (c i j).q ≤ W i) ∧
      ∀ᶠ i in atTop, capTestCost a b (X i) α M (W i) (s i) (c i) (w i) ≤ 1/((W i:ℝ)+1) := by
  let P := fun (m i : ℕ) => ((m:ℝ) ≤ splitScale (X i) α ∧ ∀ j, (c i j).q ≤ m) ∧
      capTestCost a b (X i) α M m (s i) (c i) (w i) ≤ 1/((m:ℝ)+1)
  suffices hp : ∀ᶠ m in atTop, ∀ᶠ i in atTop, P m i by
    obtain ⟨W,hW,hh⟩ := slow_selection hp
    exact ⟨W,hW,hh.mono fun _ hi => hi.1,hh.mono fun _ hi => hi.2⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop B] with m hm
  let z := fun i n => conj (capRow a b M m m (s i) (c i) (w i) n)
  have hqm : ∀ᶠ i in atTop, ∀ j, (c i j).q ≤ m :=
    hq.mono fun i hi j => Nat.cast_le (α:=ℝ) |>.mp ((hi j).trans hm)
  have hz : ∀ᶠ i in atTop, Weight (capModulus M m m) (z i) :=
    hqm.mono fun i hi => (capRow_weight a b m (s:=s i) (hw i) hi).conjugate
  have ht' := no_detection_factor hGRH ha hα hu hA he hX hK hw hs hc hB ht hd
    (capModulus_pos hM m m) (dvd_mul_right _ _) hz
  have h₁ : Tendsto (fun i => 4*(capModulus (capModulus M m m) m m:ℝ)/X i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hX
  have h₂ : Tendsto (fun i => capTestCost a b (X i) α M m (s i) (c i) (w i)) atTop (𝓝 0) := by
    have h := h₁.add (ht'.norm.const_mul 2)
    rw [norm_zero,mul_zero,add_zero] at h
    exact h
  filter_upwards [hqm,((split_grows hα).comp hX).eventually_ge_atTop m,
    h₂.eventually_le_const (by positivity : 0 < 1/((m:ℝ)+1))] with i hi hi' hi''
  exact ⟨⟨hi',hi⟩,hi''⟩

theorem globalGowers_from_mass {Y η : ℝ} {V : ℕ → ℂ} (hY : 4 ≤ Y)
    (hb : ∀ n, ‖V n‖ ≤ 1) (he : 0 < η)
    (hv : ∑ n ∈ closedDyad Y, ‖V n‖^(2^(d+1)) ≤ signalCost d η * Y) :
    globalGowers (d+1) V Y ≤ η := by
  by_contra! hn
  have hg := blockGowers_mass d hb ⌈Y⌉₊ (dyadSize Y) (dyadSize_pos hY)
  rw [← closedDyad_eq hY] at hg
  have hh := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hn he.le (by positivity : 2^(d+1) ≠ 0))
    (blockDensity_pos d)
  have hY₀ : 0 < Y/2 := by linarith
  have h₁ := mul_lt_mul_of_pos_right hh hY₀
  have h₂ := mul_le_mul_of_nonneg_left (dyadSize_lower hY) (mul_nonneg (blockDensity_pos d).le
    (pow_nonneg (he.le.trans hn.le) (2^(d+1))))
  exact (not_lt.mpr (hg.trans hv)) ((show signalCost d η * Y =
    blockDensity d * η^(2^(d+1)) * (Y/2) by unfold signalCost; ring).trans_lt (h₁.trans_le h₂))

theorem no_progression_limit (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hA : 1 ≤ A)
    (he : 2*ε < fitCost α) (hX : Tendsto X atTop atTop) (hK : Tendsto K atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A ε)
    (hB : 0 ≤ B) (hq : ∀ᶠ i in atTop, ∀ j, ((c i j).q:ℝ) ≤ B)
    (ht : ∀ᶠ i in atTop, Resonance (beta a b) (fun j => (c i j).t) (X i) B)
    (hd : ∀ᶠ i in atTop, ¬Detected (X i) (K i) (markedRow a b (s i) (w i))) (d : ℕ) :
    Tendsto (fun i => globalGowers (d+1) (markedRow a b (s i) (w i)) (X i)) atTop (𝓝 0) := by
  obtain ⟨W,hW,hz,hcost⟩ := no_progression_choice hGRH ha hM hα hu hA he hX hK hw hs hc hB hq ht hd
  let V := fun i => capProfile a b (X i) α M (W i) (W i) (s i) (c i) (w i)
  let U := fun i => markedRow a b (s i) (w i)
  have hU (i n) : ‖U i n‖ ≤ 1 := markedRow_bound (hw i) _ _ _
  have hV : ∀ᶠ i in atTop, ‖ampProduct (X i) α (s i) (c i)‖ ≤ 1 ∧ ∀ n, ‖V i n‖ ≤ 1 := by
    filter_upwards [hs,hz,hX.eventually_gt_atTop 0,
      (tendsto_log_atTop.comp hX).eventually_ge_atTop 1] with i hi hi' hx hl
    have hh := ampProduct_bound hx hα hl hi (c i)
    exact ⟨hh,capProfile_bound hh (hw i) hi'.2 _ _ _⟩
  have hg := local_periodic_reduction hGRH ha hM hα hu hA he hX hW hW hw hs hc hz
    (dyadSize_top.comp hX) 1 d
  have hgv := hg.global hX (Eventually.of_forall fun _ => le_rfl) zero_le_one
    (hV.mono fun i hi n => (norm_sub_le _ _).trans
      ((add_le_add (hU i n) (hi.2 n)).trans_eq (by norm_num)))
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

end
end AffineElliott
end
