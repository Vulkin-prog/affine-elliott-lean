module

public import AffineElliott.DirectionalPhase

/-! # Products and pullbacks of slowly varying phases -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open OAI.Erdos3
variable {ι J : Type} {K : Set (ι → ℝ)} {Ψ Φ : ℕ → (ι → ℝ) → ℂ}

theorem Waves.constants {v : ℕ → ℂ} (hv : ∀ᶠ i in atTop, ‖v i‖ ≤ 1) :
    Waves K (fun i _ => v i) := by
  refine ⟨hv.mono fun _ hi => ⟨measurable_const,fun _ => hi,fun _ _ => continuousAt_const⟩,?_⟩
  intro z hz k hk y hy
  simp

theorem Waves.mul (hf : Waves K Ψ) (hg : Waves K Φ) :
    Waves K (fun i z => Ψ i z * Φ i z) := by
  constructor
  · filter_upwards [hf.regular,hg.regular] with i hi hi'
    refine ⟨hi.measurable.mul hi'.measurable,?_,fun z hz =>
      (hi.continuous z hz).mul (hi'.continuous z hz)⟩
    intro z
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hi.disk _)).trans (hi'.disk _)
  intro z hz k hk y hy
  have h₁ := disk_mul_zero (f:=fun i => Φ (k i) (y i))
    ((hk.eventually hg.regular).mono fun _ hi => hi.disk _) (hf.slow z hz k hk y hy)
  have h₂ := disk_mul_zero (f:=fun i => Ψ (k i) z)
    ((hk.eventually hf.regular).mono fun _ hi => hi.disk _) (hg.slow z hz k hk y hy)
  have h := h₁.add h₂
  rw [zero_add] at h
  exact h.congr fun i => by ring

theorem Waves.prod {F : J → ℕ → (ι → ℝ) → ℂ} {S : Finset J} (h : ∀ j ∈ S, Waves K (F j)) :
    Waves K (fun i z => ∏ j ∈ S, F j i z) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact Waves.constants (Eventually.of_forall fun _ => norm_one.le)
  | @insert j S hj ih =>
    simp only [prod_insert hj]
    exact (h _ (mem_insert_self ..)).mul (ih fun l hl => h l (mem_insert_of_mem hl))

theorem Waves.conjugate (h : Waves K Ψ) (m : ℕ) :
    Waves K (fun i z => conjugationPower m (Ψ i z)) := by
  constructor
  · filter_upwards [h.regular] with i hi
    exact ⟨(conjugationPower_cont m).measurable.comp hi.measurable,
      fun z => (conjugationPower_norm _ _).trans_le (hi.disk z),
      fun z hz => (conjugationPower_cont m).continuousAt.comp (hi.continuous z hz)⟩
  intro z hz k hk y hy
  have hh := (conjugationPower_cont m).continuousAt.tendsto.comp (h.slow z hz k hk y hy)
  simpa only [Function.comp_def,map_sub,map_zero] using hh

theorem Waves.compose [Fintype ι] [Fintype J] (h : Waves K Ψ) {T : (J → ℝ) → (ι → ℝ)}
    {D : Set (J → ℝ)} (ht : Continuous T) (hm : Set.MapsTo T D K) :
    Waves D (fun i z => Ψ i (T z)) := by
  constructor
  · filter_upwards [h.regular] with i hi
    exact ⟨hi.measurable.comp ht.measurable,fun z => hi.disk _,
      fun z hz => (hi.continuous _ (hm hz)).comp ht.continuousAt⟩
  intro z hz k hk y hy
  exact h.slow _ (hm hz) k hk _ (ht.continuousAt.tendsto.comp hy)

end Directions

end
end AffineElliott
end
