module

public import AffineElliott.LocalMass
public import AffineElliott.CappedRow

/-! # Approximation by a bounded periodic weight times a logarithmic phase -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {X : ℕ → ℝ} {W J H : ℕ → ℕ} {w : ℕ → ℕ → ℂ} {α A ε : ℝ}
    {s : ℕ → Fin k → GeneralSite} {c : ℕ → Fin k → Candidate}

theorem local_periodic_model (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hA : 1 ≤ A) (hX : Tendsto X atTop atTop) (hW : Tendsto W atTop atTop)
    (hJ : Tendsto J atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).inBox (X i) A)
    (hz : ∀ᶠ i in atTop, W i ≤ splitScale (X i) α ∧ ∀ j, (c i j).q ≤ W i)
    (hH : Tendsto H atTop atTop) (C : ℝ) (d : ℕ) :
    UniformSmall X H C d (fun i n => modelRow a b (X i) α (s i) (c i) (w i) n -
      capProfile a b (X i) α M (W i) (J i) (s i) (c i) (w i) n) := by
  have h₁ := local_reduced ha hM hα hu hA hX hW hw hs hc hz hH C d
  have hb : ∀ᶠ i in atTop, ∀ n, ‖modelRow a b (X i) α (s i) (c i) (w i) n‖ ≤ 1 ∧
      ‖reducedRow a b (X i) α (W i) (s i) (c i) (w i) n‖ ≤ 1 ∧
      ‖capProfile a b (X i) α M (W i) (J i) (s i) (c i) (w i) n‖ ≤ 1 := by
    filter_upwards [hs, hz, hX.eventually_gt_atTop 0, (tendsto_log_atTop.comp hX).eventually_ge_atTop 1]
      with i hi hi' hx hl n
    exact ⟨modelRow_bound (hw i) hx hα hl hi _ _ _ _,
      reducedRow_bound (hw i) hx hα hl hi _ _ _ _ _,
      capProfile_bound (ampProduct_bound hx hα hl hi _) (hw i) hi'.2 _ _ _ _⟩
  apply UniformSmall.trans h₁ _ hb
  apply uniformSmall_of_mass hX hH
  · filter_upwards [hb] with i hi n
    exact (norm_sub_le _ _).trans ((add_le_add (hi n).2.1 (hi n).2.2).trans_eq (by norm_num))
  intro η hη
  filter_upwards [hs,hz,hX.eventually_ge_atTop (formSize a b),hX.eventually_gt_atTop 0,
    (tendsto_log_atTop.comp hX).eventually_ge_atTop 1,hJ.eventually (capCost_small a b hη)]
    with i hi hi' hx' hx hl hc'
  rw [Real.norm_of_nonneg (sum_nonneg fun n _ => norm_nonneg _)]
  exact (capProfile_error ha hx' hM (ampProduct_bound hx hα hl hi _) (hw i)
    hi'.2 (J i) (closedDyad_inScale hx.le)).trans (mul_le_mul_of_nonneg_right hc' hx.le)

/-- Local reduction with no rate restriction coupling the period,
the minimum length and the split, beyond the displayed inequalities. -/
theorem local_periodic_reduction (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hA : 1 ≤ A) (he : 2*ε < fitCost α) (hX : Tendsto X atTop atTop)
    (hW : Tendsto W atTop atTop) (hJ : Tendsto J atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A ε)
    (hz : ∀ᶠ i in atTop, W i ≤ splitScale (X i) α ∧ ∀ j, (c i j).q ≤ W i)
    (hH : Tendsto H atTop atTop) (C : ℝ) (d : ℕ) :
    UniformSmall X H C d (fun i n => markedRow a b (s i) (w i) n -
      capProfile a b (X i) α M (W i) (J i) (s i) (c i) (w i) n) := by
  have h₂ := local_periodic_model ha hM hα hu hA hX hW hJ hw hs
    (hc.mono fun _ hi j => (hi j).1) hz hH C d
  have hb : ∀ᶠ i in atTop, ∀ n, ‖markedRow a b (s i) (w i) n‖ ≤ 1 ∧
      ‖modelRow a b (X i) α (s i) (c i) (w i) n‖ ≤ 1 ∧
      ‖capProfile a b (X i) α M (W i) (J i) (s i) (c i) (w i) n‖ ≤ 1 := by
    filter_upwards [hs, hz, hX.eventually_gt_atTop 0, (tendsto_log_atTop.comp hX).eventually_ge_atTop 1]
      with i hi hi' hx hl n
    exact ⟨markedRow_bound (hw i) a b n,modelRow_bound (hw i) hx hα hl hi _ _ _ _,
      capProfile_bound (ampProduct_bound hx hα hl hi _) (hw i) hi'.2 _ _ _ _⟩
  apply UniformSmall.trans _ h₂ hb
  apply separated_local_gowers hX hH C d _
    (replacement_separated hGRH ha hM hα hu hA he hX hw hs hc (formGap_spec a b))
  filter_upwards [hb] with i hi n
  exact (norm_sub_le _ _).trans ((add_le_add (hi n).1 (hi n).2.1).trans_eq (by norm_num))

theorem coarse_matches (hA : 1 ≤ A) (hε : 0 < ε) (hX : Tendsto X atTop atTop)
    (hc : ∀ᶠ i in atTop, ∀ j, CoarseFit (s i j) (c i j) (X i) A) :
    ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A ε := by
  filter_upwards [hc,(tendsto_log_atTop.comp hX).eventually_ge_atTop A,
    (loglog_grows.comp hX).eventually_ge_atTop (A/ε)] with i hi hl hll j
  exact (hi j).matches hA hl (by rw [mul_comm]; exact (div_le_iff₀ hε).mp hll)

end
end AffineElliott
end
