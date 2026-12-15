module

public import AffineElliott.StrongMoments

/-! # An unrestricted number of arbitrarily slow neighbours -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M W : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ : ℝ}

/-- The norm deficit bound only uses the fixed lower bound W for the cutoff. -/
theorem free_deficit (ha : Forms a b) (hW : 0 < W)
    (hδ : 0 < δ) (he : 1/(W:ℝ) ≤ δ/formSize a b/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ s : Fin k → GeneralSite,
    (∀ j, (W:ℝ) ≤ (s j).cutoff ∧ (s j).cutoff ≤ X) →
    ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale X I →
    δ * X ≤ ‖joint a b (fun j => (s j).value) w I‖ → ∀ j, deficit (s j).f (s j).cutoff ≤ C := by
  have hc : 0 < (formSize a b:ℝ) := Nat.cast_pos.mpr (formSize_pos _ _)
  obtain ⟨C,hC,h⟩ := deficit_prefix (by positivity) hW he
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (formSize a b:ℝ)] with X hd hx s hs w hw I hi hl j
  obtain ⟨hn,hn'⟩ := form_scale_floor ha hx
  apply hd _ hn _ (hs j).1 (hs j).2 _ _ (s j).mult (s j).bounded
  apply le_trans _ (hl.trans (joint_single_bound ha hw (lin_in_scale ha hx hi) s j))
  exact (mul_le_mul_of_nonneg_left hn' (div_pos hδ hc).le).trans_eq (by field_simp)

variable {X : ℕ → ℝ} {s : ℕ → Fin k → GeneralSite} {w : ℕ → ℕ → ℂ} {I : ℕ → Finset ℕ}

def GrowingSites (X : ℕ → ℝ) (s : ℕ → Fin k → GeneralSite) :=
  (∀ j, Tendsto (fun i => (s i j).cutoff) atTop atTop) ∧
  ∀ᶠ i in atTop, ∀ j, (s i j).cutoff ≤ X i

theorem GrowingSites.comp (h : GrowingSites X s) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    GrowingSites (X ∘ r) (s ∘ r) :=
  ⟨fun j => (h.1 j).comp hr,hr.eventually h.2⟩

theorem GrowingSites.large (h : GrowingSites X s) (W : ℕ) :
    ∀ᶠ i in atTop, ∀ j, (W:ℝ) ≤ (s i j).cutoff ∧ (s i j).cutoff ≤ X i :=
  eventually_all.mpr fun j => ((h.1 j).eventually_ge_atTop W).and
    (h.2.mono fun _ hi => hi j)

theorem neighbor_contradiction (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hy : GrowingSites X s)
    (hw : ∀ i, Weight M (w i)) (hi : ∀ i, InScale (X i) (I i))
    {j : Fin k} (hs : ∀ᶠ i in atTop, (s i j).admissible (X i) α)
    (h : CentralStrong X (fun i => s i j)) (hδ : 0 < δ)
    (hl : ∀ i, δ*X i < ‖joint a b (fun l => (s i l).value) (w i) (I i)‖) : False := by
  obtain ⟨W,hW,he,hb⟩ := choose_cap k _ (formSize_pos a b) (by norm_num : (0:ℝ) < 4) (half_pos hδ)
  have h₁ := he.trans (by gcongr; linarith : δ/2/formSize a b/2 ≤ δ/formSize a b/2)
  obtain ⟨C,_,hc⟩ := free_deficit (M:=M) ha hW hδ h₁
  let v := fun i => enlargedWeight a b M W (w i) (s i)
  let A (i : ℕ) (σ : Fin k → PrimeSigns (X i)) :=
    joint a b (fun l => ((s i l).realize W (σ l)).value) (v i) (I i)
  choose σ hσ using fun i => finiteAvg_large (A i)
  let r := fun i l => (s i l).realize W (σ i l)
  have ht : CentralStrong X (fun i => (r i j).general) := by
    apply h.transfer (g:=fun i => r i j) hX (C:=2*C+lowLoss W)
    filter_upwards [hy.large W,hX.eventually hc] with i h' hc'
    exact ⟨rfl,(signed_close (s i j).mult (h' j).2 W _).trans
      (add_le_add (mul_le_mul_of_nonneg_left
        (hc' _ h' _ (hw i) _ (hi i) (hl i).le j) (by norm_num)) le_rfl)⟩
  have hz := phase_neighbors hGRH ha (mul_pos hM (smallPeriod_pos W)) hα hu hX
    (s:=r) hy.1 (w:=v) (fun i => enlarged_disk (hw i) a b W (s i)) hi (j:=j) hs ht
  obtain ⟨i,hz',hY,hx⟩ := ((hz _ (half_pos hδ)).and
    ((hy.large W).and (hX.eventually_ge_atTop (formSize a b:ℝ)))).exists
  let N := ⌊formSize a b * X i⌋₊
  let F (l : Fin k) (τ : PrimeSigns (X i)) := ((s i l).realize W τ).value
  have hg := joint_to_avg (G:=fun l => (s i l).value) (F:=F) (W:=W)
    ha (hw i) hM (lin_in_scale ha hx (hi i)) (s i) (fun l n _ => (s i l).bound n)
    (fun l τ n _ => ((s i l).realize W τ).bound n)
    (fun l => (s i l).total_error hW (hY l).1 (hY l).2 N)
  have hh := hg.trans (hb (X i) ((Nat.cast_nonneg _).trans hx) N (form_scale_floor ha hx).2)
  have hlow := (norm_sub_norm_le (joint a b (fun l => (s i l).value) (w i) (I i))
    (finiteAvg (A i))).trans hh
  exact (hl i).not_ge (by linarith only [hlow,(hσ i).trans hz'])

theorem neighbor_sums (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hy : GrowingSites X s)
    (hw : ∀ i, Weight M (w i)) (hi : ∀ᶠ i in atTop, InScale (X i) (I i))
    {j : Fin k} (hs : ∀ᶠ i in atTop, (s i j).admissible (X i) α)
    (h : CentralStrong X (fun i => s i j)) :
    negligible X (fun i => joint a b (fun l => (s i l).value) (w i) (I i)) := by
  intro ε hε
  by_contra hn
  have hf : ¬ ∀ᶠ i in atTop, InScale (X i) (I i) →
      ‖joint a b (fun l => (s i l).value) (w i) (I i)‖ ≤ ε*X i :=
    fun h' => hn (hi.mp h')
  obtain ⟨r,hr,hbad⟩ := counterseq hf
  push Not at hbad
  exact neighbor_contradiction hGRH ha hM hα hu (hX.comp hr) (hy.comp hr) (I:=I ∘ r)
    (fun i => hw (r i)) (fun i => (hbad i).1) (j:=j) (hr.eventually hs) (h.comp hr)
    hε (fun i => (hbad i).2)

end
end AffineElliott
end
