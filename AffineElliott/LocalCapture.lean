module

public import AffineElliott.LocalReplacement

/-! # Bounded conductors, bounded distances and polynomial heights from any local signal -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {X K : ℕ → ℝ} {w : ℕ → ℕ → ℂ} {α δ : ℝ} {s : ℕ → Fin k → GeneralSite}

def CoarseFit (s : GeneralSite) (c : Candidate) (Y B : ℝ) :=
  (c.q:ℝ) ≤ B ∧ |c.t| ≤ Y^B ∧ distSq s.f (twist c.χ c.t) s.cutoff ≤ B

theorem CoarseFit.unchoose {s : GeneralSite} {c : Candidate} {Y B : ℝ} (e : Bool)
    (h : CoarseFit (s.choose e) c Y B) : CoarseFit s (c.choose e) Y B := by
  cases e with
  | false => exact h
  | true =>
    refine ⟨h.1,?_,?_⟩
    · change |-c.t| ≤ Y^B
      rw [abs_neg]
      exact h.2.1
    · have he := distance_inverse c.χ c.t s.cutoff (fun n => conj (s.f n))
      simp only [starRingEnd_self_apply] at he
      exact he.trans_le h.2.2

theorem CoarseFit.matches {s : GeneralSite} {c : Candidate} {Y B ε : ℝ}
    (h : CoarseFit s c Y B) (hB : 1 ≤ B) (hl : B ≤ log Y) (he : B ≤ ε * log (log Y)) :
    c.matchesSite s Y B ε :=
  ⟨⟨h.1.trans (hl.trans ((rpow_one _).symm.le.trans
    (rpow_le_rpow_of_exponent_le (hB.trans hl) hB))), h.2.1⟩, h.2.2.trans he⟩

theorem markedRow_eq (a : Fin k → ℕ) (b : Fin k → ℤ) (s : Fin k → GeneralSite)
    (w : ℕ → ℂ) (I : Finset ℕ) :
    (∑ n ∈ I, markedRow a b s w n) = markedSum a b (fun j => (s j).f)
      (fun j => (s j).B) (fun j => (s j).cutoff) w I := rfl

/-- Inverse theorem with the exponent also allowed to diverge, even
very slowly. This is used only as an intermediate compactness step. -/
theorem coarse_dyad (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hK : Tendsto K atTop atTop) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ s : Fin k → GeneralSite, (∀ j, (s j).admissible (X i) α) →
      ∀ w : ℕ → ℂ, Weight M w →
        δ*X i ≤ ‖∑ n ∈ closedDyad (X i), markedRow a b s w n‖ →
        ∀ j, ∃ c, CoarseFit (s j) c (X i) (K i) := by
  obtain ⟨B,hB,h⟩ := inverse_at hGRH ha hM hα hu δ hδ
  filter_upwards [hX.eventually h,hX.eventually_ge_atTop 1,
    hX.eventually_ge_atTop (amplification (beta a b)*B),
    hK.eventually_ge_atTop B,hK.eventually_ge_atTop k] with i hi hx hx' hk hk' s hs w hw hl j
  obtain ⟨t,ht,hc⟩ := hi _ (closedDyad_inScale (zero_le_one.trans hx))
    (fun j => (s j).f) (fun j => (s j).B) (fun j => (s j).mult) (fun j => (s j).bounded)
    w hw (fun j => (s j).cutoff) hs hl
  obtain ⟨q,hq,hq',χ,hχ,hd⟩ := hc j
  refine ⟨⟨q,hq,χ,hχ,t j⟩, hq'.trans hk, ?_,hd.trans hk⟩
  refine (height_bound ha.2.2 hx (zero_le_one.trans hB) ht j).trans ?_
  apply (mul_le_mul_of_nonneg_right hx' (pow_nonneg (zero_le_one.trans hx) (k-1))).trans
  rw [← pow_succ', Nat.sub_add_cancel ha.1, ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hx hk'

theorem no_coarse_separated (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hK : Tendsto K atTop atTop)
    (hs : ∀ i j, (s i j).admissible (X i) α) (hw : ∀ i, Weight M (w i))
    (hmiss : ∀ i, ¬ ∀ j, ∃ c, CoarseFit (s i j) c (X i) (K i)) :
    SeparatedMoments (formGap a b) X (fun i => markedRow a b (s i) (w i)) := by
  intro ι _ hi v hv e η hη
  let g := (Fintype.equivFin (ι × Fin k)).symm
  let A := spreadSlope g a
  let B := spreadOffset g a b v
  let U := fun i l => (s i (g l).2).choose (e (g l).1)
  let r := Classical.choice hi
  have hh := coarse_dyad hGRH (spread_forms ha (formGap_spec a b) hv g)
    hM hα hu hX hK hη
  filter_upwards [hh] with i hi
  have he : (∑ n ∈ closedDyad (X i), shiftWord v e (markedRow a b (s i) (w i)) n) =
      ∑ n ∈ closedDyad (X i), markedRow A B (U i) (shiftWord v e (w i)) n := by
    unfold markedRow
    rw [shiftWord_joint g]
    simp only [A,B,U,GeneralSite.choose_value,siteRow,joint]
  rw [he]
  by_contra! hlarge
  have hc := hi (U i) (fun l => hs i (g l).2) _
    (shiftWord_weight (hw i) v e) hlarge.le
  apply hmiss i
  intro j
  obtain ⟨c,hc'⟩ := hc (g.symm (r,j))
  refine ⟨c.choose (e r), CoarseFit.unchoose (e r) ?_⟩
  simpa only [U,Equiv.apply_symm_apply] using hc'

/-- A large mean of local suprema gives a common polynomial search box
and bounded conductors and distances. Its exponent will be sharpened by
the archimedean argument. -/
theorem local_capture (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (C : ℝ) (d : ℕ) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (Y : ℝ) (H : ℕ), B ≤ Y → B ≤ H →
      ∀ s : Fin k → GeneralSite, (∀ j, (s j).admissible Y α) →
      ∀ w : ℕ → ℂ, Weight M w →
        δ*Y ≤ maxTotal Y H C (blockGowers (d+1) (markedRow a b s w)) →
        ∀ j, ∃ c, CoarseFit (s j) c Y B := by
  by_contra hf
  let B := fun i : ℕ => (i:ℝ)+1
  have hB : Tendsto B atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have bad (i : ℕ) : ∃ (Y : ℝ) (H : ℕ), B i ≤ Y ∧ B i ≤ H ∧
      ∃ s : Fin k → GeneralSite, (∀ j, (s j).admissible Y α) ∧
      ∃ w : ℕ → ℂ, Weight M w ∧
        δ*Y ≤ maxTotal Y H C (blockGowers (d+1) (markedRow a b s w)) ∧
        ¬ ∀ j, ∃ c, CoarseFit (s j) c Y (B i) := by
    by_contra! hn
    apply hf
    exact ⟨B i,by dsimp [B]; simp,hn⟩
  choose X H hX hH s hs w hw hlarge hmiss using bad
  have hx := tendsto_atTop_mono hX hB
  have hh : Tendsto H atTop atTop := tendsto_atTop_mono (fun i => by
    have hi : (i:ℝ) ≤ H i := le_trans (by dsimp [B]; simp) (hH i)
    exact_mod_cast hi) tendsto_id
  have hv := no_coarse_separated hGRH ha hM hα hu hx hB hs hw hmiss
  have hsmall := separated_local_gowers hx hh C d
    (Eventually.of_forall fun i x => (markedRow_bound (s:=s i) (hw i) a b x).trans (by norm_num)) hv
  obtain ⟨i,hi,hpos⟩ := ((hsmall (δ/2) (by positivity)).and (hx.eventually_gt_atTop 0)).exists
  have he := (hlarge i).trans ((le_abs_self _).trans hi)
  exact (not_le.mpr (mul_lt_mul_of_pos_right (half_lt_self hδ) hpos)) he

end
end AffineElliott
end
