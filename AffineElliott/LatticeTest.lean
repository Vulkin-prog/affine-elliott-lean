module

public import AffineElliott.LatticeSampling

/-! # Weighted lattice tests and uniform stability under small period shifts -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open MeasureTheory
variable {ι : Type} [Fintype ι] {B C x : ℝ} {X Y : ℕ → ℝ} {q : ℕ}
    {f g : (ι → ℤ) → ℂ} {U V : ℕ → (ι → ℤ) → ℂ}
variable {F G : ℕ → (ι → ZMod q) → (ι → ℝ) → ℂ}

structure Multiplier (X : ℕ → ℝ) (U : ℕ → (ι → ℤ) → ℂ)
    (F : ℕ → (ι → ZMod q) → (ι → ℝ) → ℂ) : Prop where
  tracks : Tracks X U F
  disk : ∀ᶠ i in atTop, ∀ p, ‖U i p‖ ≤ 1
  real : ∀ᶠ i in atTop, ∀ r, Measurable (F i r) ∧ ∀ z, ‖F i r z‖ ≤ 1

structure Test (X : ℕ → ℝ) (U : ℕ → (ι → ℤ) → ℂ)
    (F : ℕ → (ι → ZMod q) → (ι → ℝ) → ℂ) : Prop extends Multiplier X U F where
  compact : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop, Confined (X i) B (U i) ∧
    ∀ r z, F i r z ≠ 0 → ‖z‖ ≤ B

theorem Test.mean [NeZero q] (h : Test X U F) (hX : Tendsto X atTop atTop) :
    Tendsto (fun i => latticeMean (X i) (U i) - realMean q (F i)) atTop (𝓝 0) := by
  obtain ⟨B,hB,hc⟩ := h.compact
  refine sampling hX h.tracks hB zero_le_one ((hc.mono fun _ hi => hi.1).and h.disk) ?_
  filter_upwards [hc,h.real] with i hi hi' r
  exact ⟨(hi' r).1,(hi' r).2,hi.2 r⟩

theorem Test.finite (h : Test X U F) (hX : Tendsto X atTop atTop) :
    ∀ᶠ i in atTop, Function.HasFiniteSupport (U i) := by
  obtain ⟨B,hB,hc⟩ := h.compact
  filter_upwards [hc,hX.eventually_gt_atTop 0] with i hi hx
  exact hi.1.finite hx hB

theorem Test.subseq (h : Test X U F) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Test (X ∘ k) (U ∘ k) (F ∘ k) := by
  obtain ⟨B,hB,hc⟩ := h.compact
  refine ⟨⟨?_,hk.eventually h.disk,hk.eventually h.real⟩,B,hB,hk.eventually hc⟩
  filter_upwards [h.tracks] with z hz l hl p hp
  exact hz (k ∘ l) (hk.comp hl) p hp

theorem Test.mul (h : Test X U F) (g : Multiplier X V G) :
    Test X (fun i p => U i p * V i p) (fun i r z => F i r z * G i r z) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · filter_upwards [h.tracks,g.tracks] with z hz hz' k hk p hp
    have h₁ := disk_mul_zero (f:=fun i => V (k i) (p i))
      ((hk.eventually g.disk).mono fun i hi => hi _) (hz k hk p hp)
    have h₂ := disk_mul_zero (f:=fun i => F (k i) (reduce q (p i)) z)
      ((hk.eventually h.real).mono fun i hi => (hi _).2 _) (hz' k hk p hp)
    have hh := h₁.add h₂
    rw [zero_add] at hh
    exact hh.congr fun i => by ring
  · filter_upwards [h.disk,g.disk] with i hi hi' p
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hi p)).trans (hi' p)
  · filter_upwards [h.real,g.real] with i hi hi' r
    refine ⟨(hi r).1.mul (hi' r).1,fun z => ?_⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((hi r).2 z)).trans ((hi' r).2 z)
  obtain ⟨B,hB,hc⟩ := h.compact
  refine ⟨B,hB,hc.mono fun i hi => ⟨hi.1.mul _,?_⟩⟩
  exact fun r z he => hi.2 r z (left_ne_zero_of_mul he)

theorem Test.move (h : Test X U F) (hX : Tendsto X atTop atTop)
    {t : ℕ → ι → ℤ} (ht : Tendsto (fun i => scaled (X i) (t i)) atTop (𝓝 0))
    (hr : ∀ i, reduce q (t i) = 0) (hv : ∀ i p, ‖V i p‖ ≤ 1) :
    Tendsto (fun i => latticeMean (X i) (fun p => (U i (p+t i) - U i p) * V i p))
      atTop (𝓝 0) := by
  obtain ⟨B,hB,hc⟩ := h.compact
  apply lattice_zero hX (by positivity : 0 ≤ B+1) (by norm_num : (0:ℝ) ≤ 2)
  · filter_upwards [hc,h.disk,ht.norm.eventually_le_const (by simp : ‖(0 : ι → ℝ)‖ < 1)]
      with i hi hd hs
    constructor
    · intro p hp
      have he := left_ne_zero_of_mul hp
      by_cases hu : U i p = 0
      · rw [hu,sub_zero] at he
        have hy := hi.1 _ he
        rw [scaled_add] at hy
        have hy' := (norm_sub_le _ _).trans (add_le_add hy hs)
        simpa only [add_sub_cancel_right] using hy'
      exact (hi.1 _ hu).trans (le_add_of_nonneg_right zero_le_one)
    intro p
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hv i _)).trans
      ((norm_sub_le _ _).trans ((add_le_add (hd _) (hd _)).trans_eq (by norm_num)))
  filter_upwards [h.tracks] with z hz k hk p hp
  have ht' := hp.add (ht.comp hk)
  rw [add_zero] at ht'
  have hp' : Tendsto (fun i => scaled (X (k i)) (p i + t (k i))) atTop (𝓝 z) := by
    simpa only [scaled_add,Function.comp_def] using ht'
  have he (i) : reduce q (p i + t (k i)) = reduce q (p i) := by
    ext j
    have hh : (t (k i) j : ZMod q) = 0 := congrFun (hr (k i)) j
    simp [reduce,hh]
  have h₁ := (hz k hk (fun i => p i + t (k i)) hp').sub (hz k hk p hp)
  simp only [he,sub_sub_sub_cancel_right,sub_zero] at h₁
  simpa only [mul_comm] using disk_mul_zero (f:=fun i => V (k i) (p i))
    (Eventually.of_forall fun _ => hv _ _) h₁

theorem Test.small_shift (h : Test X U F) (hX : Tendsto X atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, ∀ t : ι → ℤ, ‖scaled (X i) t‖ ≤ η →
      reduce q t = 0 → ∀ v : (ι → ℤ) → ℂ, (∀ p, ‖v p‖ ≤ 1) →
      ‖latticeMean (X i) (fun p => (U i (p+t) - U i p) * v p)‖ ≤ δ := by
  by_contra! hn
  have bad (n : ℕ) := frequently_atTop.mp (hn (1/((n:ℝ)+1)) (by positivity)) n
  choose k hk t ht hr v hv hb using bad
  have hk' := tendsto_atTop_mono hk tendsto_id
  have hs : Tendsto (fun i => scaled ((X ∘ k) i) (t i)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) ht tendsto_one_div_add_atTop_nhds_zero_nat)
  have hh := ((h.subseq hk').move (hX.comp hk') hs hr hv).norm
  rw [norm_zero] at hh
  obtain ⟨n,hn⟩ := (hh.eventually_le_const hδ).exists
  exact (hb n).not_ge hn

end Directions

end
end AffineElliott
end
