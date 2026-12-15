module

public import AffineElliott.FourSigns
public import AffineElliott.DyadDensity

/-! # Prefix and moving harmonic versions of the four-sign example -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH

def halfOpenDyad (X : ℝ) := Ioc ⌊X⌋₊ ⌊2*X⌋₊

theorem halfOpenDyad_full : FullIntervals halfOpenDyad := by
  filter_upwards [eventually_ge_atTop (0:ℝ)] with X hx
  refine ⟨fun n hn => ?_,fun n h h' =>
    mem_Ioc.mpr ⟨(Nat.floor_lt hx).mpr h, Nat.le_floor h'.le⟩⟩
  obtain ⟨hn,h⟩ := mem_Ioc.mp hn
  exact ⟨((Nat.floor_lt hx).mp hn).le, (Nat.le_floor_iff (by positivity : 0 ≤ 2*X)).mp h⟩

theorem four_density (hGRH : DirichletLNonvanishingRightOfHalf)
    {θ : Fin 3 → ℝ} (hθ : ∀ i, 0 < θ i) (σ : Fin 4 → Bool) :
    DyadDensity (fourSelection θ σ) ((∏ i, (1-dickman (1/θ i))) / 16) := by
  exact four_signs hGRH halfOpenDyad_full hθ σ

theorem four_prefix (hGRH : DirichletLNonvanishingRightOfHalf)
    {θ : Fin 3 → ℝ} (hθ : ∀ i, 0 < θ i) (σ : Fin 4 → Bool) :
    Tendsto (fun X : ℝ => eventFrequency (fourSelection θ σ) (Icc 1 ⌊X⌋₊)) atTop
      (𝓝 ((∏ i, (1-dickman (1/θ i))) / 16)) := by
  exact eventFrequency_prefix (four_density hGRH hθ σ)

theorem four_harmonic (hGRH : DirichletLNonvanishingRightOfHalf)
    {θ : Fin 3 → ℝ} (hθ : ∀ i, 0 < θ i) (σ : Fin 4 → Bool)
    {ι : Type} {l : Filter ι} {U V : ι → ℝ} (huv : ∀ᶠ i in l, U i ≤ V i)
    (hm : Tendsto (fun i => mass ⌊U i⌋₊ ⌊V i⌋₊) l atTop) :
    Tendsto (fun i => harmonicFrequency (fourSelection θ σ) (U i) (V i))
      l (𝓝 ((∏ i, (1-dickman (1/θ i))) / 16)) := by
  exact eventFrequency_harmonic (four_density hGRH hθ σ) huv hm

end
end AffineElliott
end
