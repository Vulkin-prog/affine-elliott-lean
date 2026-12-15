module

public import AffineElliott.MeanChange

/-! # Sampling a varying real phase on a convex body -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open MeasureTheory
variable {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {M : ℕ} {X : ℕ → ℝ}
    {Ψ : ℕ → (ι → ℝ) → ℂ} {φ : (ι → ℝ) → ℂ} {w : ℕ → (ι → ZMod M) → ℂ}

structure Regular (K : Set (ι → ℝ)) (φ : (ι → ℝ) → ℂ) : Prop where
  measurable : Measurable φ
  disk : ∀ z, ‖φ z‖ ≤ 1
  continuous : ∀ z ∈ K, ContinuousAt φ z

structure Waves (K : Set (ι → ℝ)) (Ψ : ℕ → (ι → ℝ) → ℂ) : Prop where
  regular : ∀ᶠ i in atTop, Regular K (Ψ i)
  slow : ∀ z ∈ K, ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
    ∀ y : ℕ → ι → ℝ, Tendsto y atTop (𝓝 z) →
    Tendsto (fun i => Ψ (k i) (y i) - Ψ (k i) z) atTop (𝓝 0)

def weigh (K : Set (ι → ℝ)) (x : ℝ) (w : (ι → ZMod M) → ℂ)
    (φ : (ι → ℝ) → ℂ) (p : ι → ℤ) :=
  mask K x w p * φ (scaled x p)

def weightedWindow (K : Set (ι → ℝ)) (w : (ι → ZMod M) → ℂ)
    (φ : (ι → ℝ) → ℂ) (r : ι → ZMod M) (z : ι → ℝ) :=
  window K w r z * φ z

omit [Fintype ι] in
theorem weigh_supported (K : Set (ι → ℝ)) (X : ℕ → ℝ) (w : ℕ → (ι → ZMod M) → ℂ)
    (Ψ : ℕ → (ι → ℝ) → ℂ) :
    supported K X (fun i => weigh K (X i) (w i) (Ψ i)) :=
  Eventually.of_forall fun _ _ hp => mask_mem (left_ne_zero_of_mul hp)

omit [Fintype ι] in
theorem Regular.waves (h : Regular K φ) : Waves K (fun _ => φ) := by
  refine ⟨Eventually.of_forall (fun _ => h),?_⟩
  intro z hz k hk y hy
  simpa using ((h.continuous z hz).tendsto.comp hy).sub_const (φ z)

theorem Waves.test (h : Waves K Ψ) (hK : Body K) (hw : BoundedWeight w) (X : ℕ → ℝ) :
    Test X (fun i => weigh K (X i) (w i) (Ψ i)) (fun i => weightedWindow K (w i) (Ψ i)) := by
  have h₁ := hK.test hw X
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · filter_upwards [hK.stable] with z hz k hk p hp
    by_cases he : z ∈ K
    · have h₂ := disk_mul_zero (f:=fun i => w (k i) (reduce M (p i)))
        ((hk.eventually hw).mono fun _ hi => hi _) (h.slow z he k hk _ hp)
      apply h₂.congr'
      filter_upwards [hz _ hp] with i hi
      simp only [weigh,mask,weightedWindow,window,hi,he,ite_true,mul_sub]
    apply tendsto_const_nhds.congr'
    filter_upwards [hz _ hp] with i hi
    simp [weigh,mask,weightedWindow,window,hi,he]
  · filter_upwards [h₁.disk,h.regular] with i hi h' p
    rw [weigh,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hi p)).trans (h'.disk _)
  · filter_upwards [h₁.real,h.regular] with i hi h' r
    refine ⟨(hi r).1.mul h'.measurable,fun z => ?_⟩
    rw [weightedWindow,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((hi r).2 z)).trans (h'.disk _)
  obtain ⟨B,hB,hc⟩ := h₁.compact
  refine ⟨B,hB,?_⟩
  filter_upwards [hc] with i hi
  exact ⟨fun p hp => hi.1 p (left_ne_zero_of_mul hp),
    fun r z hz => hi.2 r z (left_ne_zero_of_mul hz)⟩

def residueAverage (M : ℕ) [NeZero M] (w : (ι → ZMod M) → ℂ) :=
  (∑ r, w r) / (M:ℂ)^Fintype.card ι

theorem periodic_limit [NeZero M] (hK : Body K) (hX : Tendsto X atTop atTop)
    {w : (ι → ZMod M) → ℂ} (hw : ∀ r, ‖w r‖ ≤ 1) (h : Regular K φ) :
    Tendsto (fun i => latticeMean (X i) (weigh K (X i) w φ))
      atTop (𝓝 ((∫ z in K, φ z) * residueAverage M w)) := by
  have hh := (h.waves.test hK (w:=fun _ => w) (Eventually.of_forall fun _ => hw) X).mean hX
  have he (r) : (∫ z, weightedWindow K w φ r z) = (∫ z in K, φ z) * w r := by
    have he' : weightedWindow K w φ r = K.indicator (fun z => φ z * w r) := by
      ext z
      by_cases hz : z ∈ K <;> simp [weightedWindow,window,hz,mul_comm]
    rw [he',integral_indicator hK.compact.isClosed.measurableSet,integral_mul_const]
  simp only [realMean,he,← mul_sum,mul_div_assoc] at hh
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_zero_iff_norm_tendsto_zero.mp hh)

end Directions

end
end AffineElliott
end
