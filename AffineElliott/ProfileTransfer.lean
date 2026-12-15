module

public import AffineElliott.BlockTest

/-! # From the two factor estimates to the maximal profile -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M d : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ} {H W : ℕ → ℕ}
    {s : ℕ → Fin k → GeneralSite} {c : ℕ → Fin k → Candidate}
    {w : ℕ → ℕ → ℂ} {α A B : ℝ}

abbrev HaarStatistic (k : ℕ) :=
  ℝ → (Fin k → GeneralSite) → (Fin k → Candidate) → (ℕ → ℂ) → ℝ

def heights (c : Fin k → Candidate) := fun j => (c j).t

def BlockTest.HasHaar (T : BlockTest a b d) (M : ℕ) (Z : HaarStatistic k) :=
  ∀ (w : ℕ → ℕ → ℂ) (s : ℕ → Fin k → GeneralSite) (c : ℕ → Fin k → Candidate) (z : ℕ → ℝ),
    (∀ i, Weight M (w i)) →
    ((∀ᶠ i in atTop, ∀ j, ((c i j).q:ℝ) ≤ z i) → conductorsEscape c →
      Tendsto (fun i => Z (z i) (s i) (c i) (w i)) atTop (𝓝 0)) ∧
    ∀ W : ℕ → ℕ, Tendsto W atTop atTop →
      (∀ᶠ i in atTop, (W i:ℝ) ≤ z i ∧ ∀ j, (c i j).q ≤ W i) →
      Tendsto (fun i => Z (z i) (s i) (c i) (w i) -
        ‖bandProduct (s i) (c i) (W i) (z i)‖^T.D *
        T.residue (capModulus M (W i) (W i))
          (capRow a b M (W i) (W i) (s i) (c i) (w i))) atTop (𝓝 0)

theorem cube_hasHaar (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (d : ℕ) :
    (cubeTest a b d).HasHaar M (haarMoment d a b M) := by
  intro w s c z hw
  exact ⟨fun hq he => haar_escape hGRH ha hM hw hq he s d,
    fun W hW hz => haar_tail ha hM hw hW hW hz s d⟩

def BlockTest.coefficient (T : BlockTest a b d) (Z : HaarStatistic k) (Y α : ℝ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) :=
  ‖ampProduct Y α s c‖^T.D * Z (splitScale Y α) s c w

def BlockTest.prediction (T : BlockTest a b d) (Z : HaarStatistic k) (Y α : ℝ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) (u m : ℕ) :=
  T.coefficient Z Y α s c w * T.realValue (heights c) u m

def cappedWeight (a : Fin k → ℕ) (b : Fin k → ℤ) (Y α : ℝ) (M W : ℕ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) (n : ℕ) :=
  capAmplitude Y α W s c * capRow a b M W W s c w n

theorem amplitude_eventually (hα : 0 < α) (hX : Tendsto X atTop atTop)
    (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α) (c : ℕ → Fin k → Candidate) :
    ∀ᶠ i in atTop, ‖ampProduct (X i) α (s i) (c i)‖ ≤ 1 := by
  filter_upwards [hs,hX.eventually_gt_atTop 0,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1]
    with i hi hx hl
  exact ampProduct_bound hx hα hl hi _

variable {Z : HaarStatistic k} {T : BlockTest a b d}

theorem BlockTest.HasHaar.cap (h : T.HasHaar M Z) (hM : 0 < M)
    (hw : ∀ i, Weight M (w i)) (hW : Tendsto W atTop atTop)
    (hz : ∀ᶠ i in atTop, (W i:ℝ) ≤ splitScale (X i) α ∧ ∀ j, (c i j).q ≤ W i)
    (hs : ∀ᶠ i in atTop, ‖ampProduct (X i) α (s i) (c i)‖ ≤ 1) :
    Tendsto (fun i => T.coefficient Z (X i) α (s i) (c i) (w i) -
      T.residue (capModulus M (W i) (W i))
        (cappedWeight a b (X i) α M (W i) (s i) (c i) (w i))) atTop (𝓝 0) := by
  have hb := hs.mono fun i hi => show ‖‖ampProduct (X i) α (s i) (c i)‖^T.D‖ ≤ 1 by
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (norm_nonneg _) hi
  apply (disk_mul_zero hb ((h w s c (fun i => splitScale (X i) α) hw).2 W hW hz)).congr'
  filter_upwards [hs,hz] with i hi hi'
  have he := T.residue_scale (capModulus_pos hM (W i) (W i))
    (capRow_weight a b (W i) (s:=s i) (hw i) hi'.2) _ (capAmplitude_bound hi (W i))
  unfold cappedWeight
  rw [he,BlockTest.coefficient,capAmplitude,norm_mul,mul_pow,mul_assoc,mul_sub,bandProduct]

theorem BlockTest.HasHaar.bounded (h : T.HasHaar M Z) (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hA : 1 ≤ A)
    (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A (fitCost α/4))
    (hq : ∀ᶠ i in atTop, ∀ j, ((c i j).q:ℝ) ≤ B) (C : ℝ) :
    LocalSmall X H C (fun i => T.error (markedRow a b (s i) (w i))
      (T.coefficient Z (X i) α (s i) (c i) (w i)) (heights (c i))) := by
  let U := fun W i => cappedWeight a b (X i) α M W (s i) (c i) (w i)
  let f := fun W i => phaseRow (U W i) (logPhase a b (heights (c i)))
  let r := fun W i => T.residue (capModulus M W W) (U W i)
  let P := fun (m : ℕ) i => (m:ℝ) ≤ splitScale (X i) α ∧ ∀ j, (c i j).q ≤ m
  let e := fun W i => T.error (f W i) (r W i) (heights (c i))
  have hs' := amplitude_eventually hα hX hs c
  have he : ∀ᶠ W in atTop, LocalSmall X H C (e W) ∧ ∀ᶠ i in atTop, P W i := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop B] with m hm
    have hp : ∀ᶠ i in atTop, P m i ∧ Weight (capModulus M m m) (U m i) := by
      filter_upwards [hq,hs',((split_grows hα).comp hX).eventually_ge_atTop m]
        with i hi hi' hz
      have hqm (j) : (c i j).q ≤ m := Nat.cast_le (α:=ℝ) |>.mp ((hi j).trans hm)
      exact ⟨⟨hz,hqm⟩,(capRow_weight a b m (s:=s i) (hw i) hqm).scale (capAmplitude_bound hi' m)⟩
    exact ⟨T.fixed ha (capModulus_pos hM m m) (hp.mono fun _ hi => hi.2) hX hH
      (t:=fun i => heights (c i)) (A:=A) (hc.mono fun _ hi j => (hi j).1.2) C,
      hp.mono fun _ hi => hi.1⟩
  obtain ⟨W,hW,hp,hf⟩ := negligible_choice (P:=P)
    (F:=fun m i => maxTotal (X i) (H i) C (e m i)) hX he
  have hv := local_periodic_reduction hGRH ha hM hα hu hA
    (by linarith only [fitCost_pos hα] : 2*(fitCost α/4) < fitCost α) hX hW hW hw hs hc hp hH C d
  have hU : ∀ᶠ i in atTop, Weight (capModulus M (W i) (W i)) (U (W i) i) :=
    (hs'.and hp).mono fun i hi => (capRow_weight a b (W i) (s:=s i) (hw i) hi.2.2).scale
      (capAmplitude_bound hi.1 _)
  exact T.transfer ha hX (g:=fun i => f (W i) i) (p:=fun i => r (W i) i)
    (Eventually.of_forall fun i => markedRow_bound (hw i) _ _)
    (hU.mono fun _ hi => phaseRow_bound hi _) hv
    (hU.mono fun _ hi => T.residue_bound (capModulus_pos hM _ _) hi) (h.cap hM hw hW hp hs') hf

theorem BlockTest.HasHaar.supplied (h : T.HasHaar M Z) (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hA : 1 ≤ A)
    (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A (fitCost α/4)) (C : ℝ) :
    LocalSmall X H C (fun i => T.error (markedRow a b (s i) (w i))
      (T.coefficient Z (X i) α (s i) (c i) (w i)) (heights (c i))) := by
  apply LocalSmall.conductors c
  · intro I hi B hq
    exact h.bounded hGRH ha hM hα hu hA (hX.comp hi) (hH.comp hi) (s:=s ∘ I) (c:=c ∘ I)
      (w:=w ∘ I) (fun i => hw (I i)) (hi.eventually hs) (hi.eventually hc)
      (B:=B) (Eventually.of_forall hq) C
  intro I hi he
  have ht := hX.comp hi
  have hq : ∀ᶠ i in atTop, ∀ j, ((c (I i) j).q:ℝ) ≤ splitScale (X (I i)) α := by
    filter_upwards [hi.eventually hc,ht.eventually (short_modulus hA hα)] with i hci hi' j
    exact (hi' _ (c (I i) j).pos (hci j).1.1).1
  have hr := (h (w ∘ I) (s ∘ I) (c ∘ I) (fun i => splitScale (X (I i)) α)
    (fun i => hw (I i))).1 hq he
  have hb := (hi.eventually (amplitude_eventually hα hX hs c)).mono fun i hh =>
    show ‖‖ampProduct (X (I i)) α (s (I i)) (c (I i))‖^T.D‖ ≤ 1 by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_one₀ (norm_nonneg _) hh
  have hv := local_escape hGRH ha hM hα hu hA ht (hH.comp hi) (s:=s ∘ I) (c:=c ∘ I)
    (w:=w ∘ I) (fun i => hw (I i)) (hi.eventually hs) (hi.eventually hc) he C d
  exact T.escape ha ht (Eventually.of_forall fun i => markedRow_bound (hw (I i)) _ _)
    hv (disk_mul_zero hb hr) (fun i => heights (c (I i)))

/-- At a missing site the full vector of candidates does not exist. -/
def SearchResult (s : Fin k → GeneralSite) (Y α : ℝ) (d : ℕ) :
    Option (Fin k → Candidate) → Prop
  | none => ¬∃ c : Fin k → Candidate, ∀ j, (c j).localStandard (s j) k d Y α
  | some c => ∀ j, (c j).localStandard (s j) k d Y α

theorem searchResult_exists (s : Fin k → GeneralSite) (Y α : ℝ) (d : ℕ) :
    ∃ r, SearchResult s Y α d r := by
  by_cases h : ∃ c : Fin k → Candidate, ∀ j, (c j).localStandard (s j) k d Y α
  · obtain ⟨c,hc⟩ := h
    exact ⟨some c,hc⟩
  exact ⟨none,h⟩

def BlockTest.chosen (T : BlockTest a b d) (Z : HaarStatistic k) (Y α : ℝ)
    (s : Fin k → GeneralSite) (w : ℕ → ℂ) (r : Option (Fin k → Candidate)) (u m : ℕ) :=
  match r with
  | none => 0
  | some c => T.prediction Z Y α s c w u m

theorem BlockTest.HasHaar.profile (h : T.HasHaar M Z) (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hh : ∀ᶠ i in atTop, H i ≤ (closedDyad (X i)).card)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    {r : ℕ → Option (Fin k → Candidate)}
    (hr : ∀ᶠ i in atTop, SearchResult (s i) (X i) α d (r i)) (C : ℝ) :
    LocalSmall X H C (fun i u m => |T.value (markedRow a b (s i) (w i)) u m -
      T.chosen Z (X i) α (s i) (w i) (r i) u m|) := by
  apply LocalSmall.alternatives (fun i => ∃ c, r i = some c)
  · intro I hi hI
    choose c hc using hI
    have hfit : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s (I i) j) (X (I i))
        ((k:ℝ)+d+1) (fitCost α/4) := by
      filter_upwards [hi.eventually hr,(tendsto_log_atTop.comp (hX.comp hi)).eventually_ge_atTop 1]
        with i hi' hl j
      rw [hc i,SearchResult] at hi'
      exact localStandard_matches (hi' j) hl
    simp only [Function.comp_def,hc,BlockTest.chosen]
    exact h.supplied hGRH ha hM hα hu (A:=(k:ℝ)+d+1) (by simp; positivity)
      (hX.comp hi) (hH.comp hi) (s:=s ∘ I) (c:=c) (w:=w ∘ I) (fun i => hw (I i))
      (hi.eventually hs) hfit C
  intro I hi hI
  have hnone : ∀ᶠ i in atTop, r (I i) = none :=
    hI.mono fun i he => by cases h' : r (I i) with
    | none => rfl
    | some c => exact (he ⟨c,h'⟩).elim
  have hmiss := local_missing hGRH ha hM hα hu (hX.comp hi) (hH.comp hi) (hi.eventually hh)
    (s:=s ∘ I) (w:=w ∘ I) (fun i => hw (I i)) (hi.eventually hs) C d
    ((hnone.and (hi.eventually hr)).mono fun i he => by
      have h' := he.2
      rw [he.1,SearchResult] at h'
      exact h')
  have he := T.zero (hX.comp hi) (Eventually.of_forall fun i => markedRow_bound (hw (I i)) _ _) hmiss
  intro ε hε
  filter_upwards [hnone,he ε hε] with i hi' he'
  simpa only [Function.comp_def,hi',BlockTest.chosen,sub_zero] using he'

end
end AffineElliott
end
