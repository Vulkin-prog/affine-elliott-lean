module

public import AffineElliott.BoxUniformity
public import AffineElliott.ClassInverse

/-! # Theorem 9.1, simultaneous inversion and detection on a box -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
variable {ι G : Type} [Fintype ι] [Fintype G] {K : Set (ι → ℝ)} {u : G → ι → ℤ}
    {L : G → Parallel} {M d : ℕ} {α B δ x : ℝ} {X : ℕ → ℝ}
    {S : ℕ → SiteData L} {E : ℕ → FitData L} {w : ℕ → (ι → ZMod M) → ℂ}

theorem boxes_small (hG : Input L) (h : Geometry K u) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (hB : 1 ≤ B) (hX : Tendsto X atTop atTop)
    (hs : Growing L X S α) (hw : BoundedWeight w)
    (he : ∀ᶠ i in atTop, Fitted L (S i) (E i) (X i) B)
    (hb : BoxSmall K X (fun i => productRow L u (S i) (w i))) (d : ℕ) :
    RegionSmall K X d (fun i => productRow L u (S i) (w i)) :=
  box_uniformity h hX hM hw (rows_disk S) hb (models_disk hu hX hs E)
    (fun j => quiet_difference (hG j) (L j).forms hα hu hB hX (hs j)
      (e:=fun i => E i j) (he.mono fun _ hi => hi j))
    (g:=fun i => arithmetic L (X i) α (S i) (E i)) (arithmetic_approx hX he α)
    (envelopes h hu (zero_le_one.trans hB) hX hs he) (factors h hu hX hs E) d

theorem box_detection (hG : Input L) (h : Geometry K u) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (d : ℕ) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x → ∀ s : SiteData L, Admissible L s x α B →
      ∀ w : (ι → ZMod M) → ℂ, (∀ r, ‖w r‖ ≤ 1) →
        δ ≤ regionNorm K (d+1) (productRow L u s w) x →
        Found K x B (productRow L u s w) := by
  obtain ⟨B,hB,hfit⟩ := class_inverse hG h hM hα hu d hδ
  by_contra! hn
  let R (i : ℕ) := max B (i:ℝ)
  have hr (i) : B ≤ R i := le_max_left _ _
  have hR : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right _ _) tendsto_natCast_atTop_atTop
  choose X hx S hs w hw hl he using fun i => hn (R i) (hB.trans (hr i))
  have hX := tendsto_atTop_mono hx hR
  choose E hE using fun i => hfit _ ((hr i).trans (hx i)) _ ((hs i).lower (hr i)) _ (hw i) (hl i)
  have hs' : Growing L X S α := fun j r =>
    (hR.eventually_ge_atTop r).mono fun i hi => (hs i j).lower hi
  have hb := small_boxes (A:=fun i => productRow L u (S i) (w i)) (K:=K)
    hX hR (Eventually.of_forall he)
  have hh := boxes_small hG h hM hα hu hB hX hs' (w:=w) (Eventually.of_forall hw)
    (E:=E) (Eventually.of_forall hE) hb d
  unfold RegionSmall at hh
  obtain ⟨i,hi⟩ := (hh.eventually_lt_const hδ).exists
  exact hi.not_ge (hl i)

theorem Found.enlarge {C : ℝ} {A : (ι → ℤ) → ℂ} (h : Found K x B A) (hc : B ≤ C) :
    Found K x C A := by
  obtain ⟨q,hq,hb,p,r,h₁⟩ := h
  exact ⟨q,hq,hb.trans hc,p,r,h₁.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))⟩

theorem multi_inverse (hG : Input L) (h : Geometry K u) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (d : ℕ) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x → ∀ s : SiteData L, Admissible L s x α B →
      ∀ w : (ι → ZMod M) → ℂ, (∀ r, ‖w r‖ ≤ 1) →
        δ ≤ regionNorm K (d+1) (productRow L u s w) x →
        Found K x B (productRow L u s w) ∧
        ∃ e : FitData L, Fitted L s e x B ∧ ∀ j r,
          |(e j r).t| ≤ amplification (beta (L j).a (L j).b) * B * x^(L j).k := by
  obtain ⟨B,hB,h₁⟩ := class_inverse hG h hM hα hu d hδ
  obtain ⟨D,_,h₂⟩ := box_detection hG h hM hα hu d hδ
  have hb := le_max_left B D
  have hd := le_max_right B D
  refine ⟨max B D,hB.trans hb,?_⟩
  intro x hx s hs w hw hn
  obtain ⟨e,he⟩ := h₁ x (hb.trans hx) s (hs.lower hb) w hw hn
  have ht := hB.trans (hb.trans hx)
  have hf : Fitted L s e x (max B D) := fun j => (he j).enlarge (zero_le_one.trans ht) hb
  exact ⟨(h₂ x (hd.trans hx) s (hs.lower hd) w hw hn).enlarge hd,
    e,hf,hf.heights ht (hB.trans hb)⟩

end Directions

end
end AffineElliott
end
