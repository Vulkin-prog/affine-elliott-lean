module

public import AffineElliott.WeylInverse
public import AffineElliott.PolyCut
public import AffineElliott.GowersInverse

/-! # Corollary 7.3, simultaneous inversion and localization of all polynomial coefficients -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M d : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ : ℝ}

theorem twist_removal {Y : ℝ} {I : Finset ℕ} {p : Polynomial ℝ} {f g : ℕ → ℂ}
    (hy : 4 ≤ Y) (hi : InScale Y I) (hδ : 0 < δ) (hp : p.natDegree ≤ d+1)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (he : δ*Y ≤ ‖∑ n ∈ I, polyTwist f p n‖)
    (hl : ‖∑ n ∈ I, polyTwist g p n‖ < δ/2*Y) :
    cutLevel d (δ/2/2) ≤ globalGowers (d+2) (fun n => f n-g n) Y := by
  apply global_from_twist_two hy hi (half_pos hδ) _ hp
  · have hh : (∑ n ∈ I, polyTwist (fun n => f n-g n) p n) =
        (∑ n ∈ I, polyTwist f p n) - ∑ n ∈ I, polyTwist g p n := by
      simp only [polyTwist,sub_mul,sum_sub_distrib]
    rw [hh]
    exact (show δ/2*Y ≤ ‖∑ n ∈ I, polyTwist f p n‖ - ‖∑ n ∈ I, polyTwist g p n‖ by linarith).trans
      (norm_sub_norm_le _ _)
  · intro n
    exact (norm_sub_le _ _).trans ((add_le_add (hf n) (hg n)).trans_eq (by norm_num))

/-- A large twisted signal persists for some bounded cutoff in the
sense needed for applying a fixed-period inverse theorem. -/
theorem twist_capture (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (d : ℕ) (hδ : 0 < δ) {B : ℝ} :
    ∃ W : ℕ, B ≤ (W:ℝ) ∧ ∀ᶠ Y : ℝ in atTop, ∀ s : Fin k → GeneralSite,
      (∀ j, (s j).admissible Y α) → ∀ c : Fin k → Candidate,
      (∀ j, (c j).matchesSite (s j) Y (k+1) (fitCost α/4)) → (∀ j, ((c j).q:ℝ) ≤ B) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale Y I → ∀ p : Polynomial ℝ,
      p.natDegree ≤ d+1 → δ*Y ≤ ‖∑ n ∈ I, polyTwist (markedRow a b s w) p n‖ →
      δ/2*Y ≤ ‖∑ n ∈ I, polyTwist (capProfile a b Y α M W W s c w) p n‖ := by
  by_contra hf
  let W := fun i : ℕ => ⌈B⌉₊+i
  have hW : Tendsto W atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left i ⌈B⌉₊) tendsto_id
  have hW' (i) : B ≤ (W i:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have bad (i : ℕ) : ∃ Y : ℝ, i ≤ Y ∧ W i ≤ splitScale Y α ∧
      ∃ s : Fin k → GeneralSite, (∀ j, (s j).admissible Y α) ∧ ∃ c : Fin k → Candidate,
      (∀ j, (c j).matchesSite (s j) Y (k+1) (fitCost α/4)) ∧ (∀ j, ((c j).q:ℝ) ≤ B) ∧
      ∃ w : ℕ → ℂ, Weight M w ∧ ∃ I : Finset ℕ, InScale Y I ∧ ∃ p : Polynomial ℝ,
      p.natDegree ≤ d+1 ∧ δ*Y ≤ ‖∑ n ∈ I, polyTwist (markedRow a b s w) p n‖ ∧
      ‖∑ n ∈ I, polyTwist (capProfile a b Y α M (W i) (W i) s c w) p n‖ < δ/2*Y := by
    by_contra! hn
    apply hf
    refine ⟨W i,hW' i,?_⟩
    filter_upwards [eventually_ge_atTop (i:ℝ),(split_grows hα).eventually_ge_atTop (W i)]
      with Y hy hz
    exact hn _ hy hz
  choose X hX hz s hs c hc hq w hw I hi p hp he hl using bad
  have hx : Tendsto X atTop atTop := tendsto_atTop_mono hX tendsto_natCast_atTop_atTop
  have hm (i j) : (c i j).q ≤ W i := Nat.cast_le (α:=ℝ) |>.mp ((hq i j).trans (hW' i))
  have hh := local_periodic_reduction hGRH ha hM hα hu (show 1 ≤ (k:ℝ)+1 by simp)
    (show 2*(fitCost α/4) < fitCost α by linarith [fitCost_pos hα]) hx hW hW hw
    (Eventually.of_forall hs) (Eventually.of_forall hc) (Eventually.of_forall fun i => ⟨hz i,hm i⟩)
    (dyadSize_top.comp hx) 1 (d+1)
  let V := fun i => capProfile a b (X i) α M (W i) (W i) (s i) (c i) (w i)
  have hv : ∀ᶠ i in atTop, ∀ n, ‖V i n‖ ≤ 1 := by
    filter_upwards [hx.eventually_gt_atTop 0,(tendsto_log_atTop.comp hx).eventually_ge_atTop 1]
      with i hy hlog
    exact capProfile_bound (ampProduct_bound hy hα hlog (hs i) _) (hw i) (hm i) _ _ _
  have hg := hh.global hx (Eventually.of_forall fun _ => le_rfl) zero_le_one
    (hv.mono fun i hv' n => (norm_sub_le _ _).trans ((add_le_add
      (markedRow_bound (hw i) a b n) (hv' n)).trans_eq (by norm_num)))
  obtain ⟨i,hy,hv',hg'⟩ := ((hx.eventually_ge_atTop 4).and
    (hv.and (hg.eventually_lt_const (cutLevel_pos d (half_pos (half_pos hδ)))))).exists
  exact hg'.not_ge (twist_removal hy (hi i) hδ (hp i) (markedRow_bound (hw i) a b)
    hv' (he i) (hl i))

/-- Corollary 7.3. The common denominator is fixed before the choice of
scale, sites, interval and polynomial. This also permits constant phases. -/
theorem polynomial_inverse (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (d : ℕ) (hδ : 0 < δ) :
    ∃ q : ℕ, 0 < q ∧ ∃ K : ℝ, 1 ≤ K ∧ (q:ℝ) ≤ K ∧
    ∀ᶠ Y : ℝ in atTop, ∀ s : Fin k → GeneralSite, (∀ j, (s j).admissible Y α) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale Y I →
      ∀ p : Polynomial ℝ, p.natDegree ≤ d →
        δ*Y ≤ ‖∑ n ∈ I, polyTwist (markedRow a b s w) p n‖ →
        Simultaneous (beta a b) (fun j => (s j).f) (fun j => (s j).cutoff) Y K ∧
        Detected Y K (markedRow a b s w) ∧ RationalBox d q Y K p := by
  obtain ⟨B,hB,hg⟩ := gowers_inverse hGRH ha hM hα hu (d+1) (cutLevel_pos d hδ)
  obtain ⟨W,hW,hr⟩ := twist_capture hGRH ha hM hα hu d hδ (B:=B)
  let L := slopeCost (beta a b) 0 * (k*B)
  have hL : 0 ≤ L := mul_nonneg (slopeCost_nonneg _ _) (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hB))
  obtain ⟨q,hq,D,hD,hd⟩ := weighted_weyl d _ (capModulus_pos hM W W) L hL _ (half_pos hδ)
  let K := max B (max D (q:ℝ))
  have h₁ : B ≤ K := le_max_left _ _
  have h₂ : max D (q:ℝ) ≤ K := le_max_right _ _
  refine ⟨q,hq,K,hB.trans h₁,(le_max_right _ _).trans h₂,?_⟩
  filter_upwards [hg,hr,hd,simultaneous_candidates ha hα hB,eventually_ge_atTop 4,
    eventually_ge_atTop (2*shiftRadius (beta a b)),tendsto_log_atTop.eventually_ge_atTop 1]
    with Y hg' hr' hd' hc hy hy' hl s hs w hw I hi p hp he
  have hp' := hp.trans (Nat.le_succ d)
  have hx : 0 < Y := by linarith
  obtain ⟨ht,ht'⟩ := hg' s hs w hw (global_from_twist hy hi hδ (markedRow_bound hw a b) hp' he)
  refine ⟨ht.enlarge hx.le h₁,ht'.enlarge hx.le h₁,?_⟩
  obtain ⟨c,hc',hq',hres⟩ := hc _ ht
  have hsig := hr' s hs c hc' hq' w hw I hi p hp' he
  have hm (j) : (c j).q ≤ W := Nat.cast_le (α:=ℝ) |>.mp ((hq' j).trans hW)
  have hweight : WeylWeight I Y (capModulus M W W) L (capProfile a b Y α M W W s c w) :=
    ⟨_,_, (capRow_weight a b W (s:=s) hw hm).scale
      (capAmplitude_bound (ampProduct_bound hx hα hl hs c) W),SlowOn.log ha hy' hi hres,rfl⟩
  have hrat := hd' I hi _ hweight p hp hsig
  exact fun j hj hj' => (hrat j hj hj').trans (div_le_div_of_nonneg_right
    ((le_max_left _ _).trans h₂) (by positivity))

end
end AffineElliott
end
