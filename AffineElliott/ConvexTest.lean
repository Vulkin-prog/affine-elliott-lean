module

public import AffineElliott.QuietLine
public import Mathlib.Analysis.Convex.Measure

/-! # Compact convex windows, including all polytopes with interior -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open MeasureTheory OAI.Erdos3
variable {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {M s : ℕ} {u : ι → ℤ}
    {X : ℕ → ℝ} {w : ℕ → (ι → ZMod M) → ℂ} {x : ℝ}

structure Body (K : Set (ι → ℝ)) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  inside : (interior K).Nonempty

def Positive (K : Set (ι → ℝ)) (u : ι → ℤ) := ∀ z ∈ K, 0 < form u z

omit [Fintype ι] in
theorem Body.nonempty (h : Body K) : K.Nonempty := h.inside.mono interior_subset

theorem Body.bound (h : Body K) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, ‖z‖ ≤ B := by
  obtain ⟨B,hB⟩ := h.compact.exists_bound_of_continuousOn (continuous_id.continuousOn)
  exact ⟨max B 0,le_max_right ..,fun z hz => (hB z hz).trans (le_max_left ..)⟩

theorem Body.volume_pos (h : Body K) : 0 < volume.real K := by
  have hp := (isOpen_interior.measure_pos volume h.inside).trans_le (measure_mono interior_subset)
  exact ENNReal.toReal_pos hp.ne' h.compact.measure_lt_top.ne

theorem Body.stable (h : Body K) :
    ∀ᵐ z : ι → ℝ, ∀ y : ℕ → ι → ℝ, Tendsto y atTop (𝓝 z) →
      ∀ᶠ i in atTop, y i ∈ K ↔ z ∈ K := by
  have hf : ∀ᵐ z, z ∉ frontier K := by
    rw [ae_iff]
    simp only [not_not,Set.ofPred_mem_eq]
    exact h.convex.addHaar_frontier volume
  filter_upwards [hf] with z hz y hy
  by_cases he : z ∈ K
  · have hh : z ∈ interior K := by
      by_contra hn
      exact hz ⟨subset_closure he,hn⟩
    exact (hy.eventually (mem_interior_iff_mem_nhds.mp hh)).mono fun _ hi => iff_of_true hi he
  have h₀ := hy.eventually (h.compact.isClosed.isOpen_compl.mem_nhds
    (show z ∈ Kᶜ from he))
  exact h₀.mono fun _ hi => iff_of_false hi he

theorem Positive.nonzero (h : Positive K u) (hk : Body K) : u ≠ 0 := by
  intro he
  obtain ⟨z,hz⟩ := hk.nonempty
  have h' := h z hz
  simp [he,form,dotProduct] at h'

theorem Positive.band (h : Positive K u) (hk : Body K) :
    ∃ c C : ℝ, 0 < c ∧ ∀ z ∈ K, form u z ∈ Set.Icc c C := by
  obtain ⟨z,hz,hl⟩ := hk.compact.exists_isMinOn hk.nonempty (form_continuous u).continuousOn
  obtain ⟨y,hy,hr⟩ := hk.compact.exists_isMaxOn hk.nonempty (form_continuous u).continuousOn
  exact ⟨_,_,h z hz,fun x hx => ⟨hl hx,hr hx⟩⟩

def mask (K : Set (ι → ℝ)) (x : ℝ) (w : (ι → ZMod M) → ℂ) (p : ι → ℤ) :=
  if scaled x p ∈ K then w (reduce M p) else 0

def window (K : Set (ι → ℝ)) (w : (ι → ZMod M) → ℂ) (r : ι → ZMod M) (z : ι → ℝ) :=
  if z ∈ K then w r else 0

theorem Body.test (h : Body K) (hw : ∀ᶠ i in atTop, ∀ r, ‖w i r‖ ≤ 1) (X : ℕ → ℝ) :
    Test X (fun i => mask K (X i) (w i)) (fun i => window K (w i)) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · filter_upwards [h.stable] with z hz k hk p hp
    apply tendsto_const_nhds.congr'
    filter_upwards [hz _ hp] with i hi
    simp only [mask,window,hi,sub_self]
  · filter_upwards [hw] with i hi p
    unfold mask
    split
    · exact hi _
    simp
  · filter_upwards [hw] with i hi r
    refine ⟨Measurable.ite h.compact.isClosed.measurableSet measurable_const measurable_const,?_⟩
    intro z
    unfold window
    split
    · exact hi _
    simp
  obtain ⟨B,hB,hb⟩ := h.bound
  refine ⟨B,hB,Eventually.of_forall fun i => ⟨fun p hp => hb _ ?_,fun r z hz => hb _ ?_⟩⟩
  · by_contra he
    exact hp (by simp [mask,he])
  by_contra he
  exact hz (by simp [window,he])

omit [Fintype ι] in
theorem mask_mem {w : (ι → ZMod M) → ℂ} {p : ι → ℤ} (h : mask K x w p ≠ 0) :
    scaled x p ∈ K := by
  by_contra he
  exact h (by simp [mask,he])

def density (K : Set (ι → ℝ)) (x : ℝ) :=
  latticeMean x (mask K (M:=1) x (fun _ => 1))

theorem Body.density_limit (h : Body K) (hX : Tendsto X atTop atTop) :
    Tendsto (fun i => density K (X i)) atTop (𝓝 (volume.real K:ℂ)) := by
  have h₁ := (h.test (M:=1) (w:=fun _ _ => 1)
    (Eventually.of_forall fun _ _ => norm_one.le) X).mean hX
  have he : realMean 1 (window K (fun _ => 1)) = (volume.real K:ℂ) := by
    have hr (r : ι → ZMod 1) : (∫ z, window K (fun _ => 1) r z) = (volume.real K:ℂ) := by
      change (∫ z, K.indicator (fun _ => (1:ℂ)) z) = _
      rw [integral_indicator_const _ h.compact.isClosed.measurableSet]
      simp
    simp [realMean,hr]
  simp only [he] at h₁
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_zero_iff_norm_tendsto_zero.mp h₁)

end Directions

end
end AffineElliott
end
