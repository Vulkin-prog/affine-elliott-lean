module

public import AffineElliott.Inverse
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Corrected Elliott in the notation of Tao and Teräväinen -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH

/-- The distance in Tao–Teräväinen, Conjecture 1.3, is an infimum before squaring. -/
theorem strong_of_infimum {f : ℕ → ℂ}
    (h : ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q,
      Tendsto (fun X : ℝ => sInf ((fun t : ℝ => √(distSq f (twist χ t) X)) ''
        {t : ℝ | |t| ≤ X})) atTop atTop) : Strong f := by
  intro q hq χ C
  filter_upwards [(h q hq χ).eventually (eventually_gt_atTop (√C))] with X hX t ht
  have hb : BddBelow ((fun t : ℝ => √(distSq f (twist χ t) X)) '' {t : ℝ | |t| ≤ X}) := by
    refine ⟨0,?_⟩
    rintro _ ⟨t,_,rfl⟩
    exact sqrt_nonneg _
  exact lt_of_not_ge fun hle => (not_lt_of_ge (sqrt_le_sqrt hle))
    (lt_of_lt_of_le hX (csInf_le hb ⟨t,ht,rfl⟩))

/-- Divergence of the mass used to normalize the harmonic mean. -/
theorem prefix_mass_tendsto : Tendsto (fun N : ℕ => mass 0 N) atTop atTop := by
  have grow : Tendsto (fun N : ℕ => log ((N+1:ℕ):ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine tendsto_atTop_mono (fun N => ?_) grow
  have eq : Ioc 0 N = Icc 1 N := by ext i; simp [Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero]
  simpa only [mass,eq,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
    one_div] using log_add_one_le_harmonic N

variable {k : ℕ} {b : Fin k → ℤ}

/-- Both assertions of Tao–Teräväinen, Conjecture 1.3, in one statement.
The average is divided by the exact number of terms or their harmonic mass.
As in the paper a nonpositive argument contributes zero. -/
theorem corrected_elliott (hGRH : DirichletLNonvanishingRightOfHalf)
    (hb : Function.Injective b) (g : Fin k → ℕ → ℂ)
    (hg : ∀ i, MultiplicativeDisk (g i))
    (h : ∃ j, ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q,
      Tendsto (fun X : ℝ => sInf ((fun t : ℝ => √(distSq (g j) (twist χ t) X)) ''
        {t : ℝ | |t| ≤ X})) atTop atTop) :
    Tendsto (fun X : ℝ =>
      (∑ n ∈ Icc 1 ⌊X⌋₊, ∏ i, positivePart (g i) ((n:ℤ) + b i).toNat) /
        (⌊X⌋₊:ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun X : ℝ =>
      (∑ n ∈ Icc 1 ⌊X⌋₊, (∏ i, positivePart (g i) ((n:ℤ) + b i).toNat) / (n:ℂ)) /
        ((∑ n ∈ Icc 1 ⌊X⌋₊, 1/(n:ℝ)):ℂ)) atTop (𝓝 0) := by
  obtain ⟨j,hj⟩ := h
  have hs := strong_of_infimum hj
  have ha : Forms (fun _ => 1) b := by
    refine ⟨Nat.zero_lt_of_lt j.isLt, fun _ => one_pos, ?_⟩
    intro i l he
    exact hb (by simpa [beta] using he)
  have hw : Weight 1 (fun _ => 1) := ⟨fun _ => rfl,fun _ => by simp⟩
  have hn : Tendsto (fun X : ℝ => (⌊X⌋₊:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  constructor
  · have hr := elliott_ordinary hGRH ha one_pos (j:=j) hs (fun _ => g) (fun _ _ => 1)
      (fun _ => hg) (fun _ => hw) (fun _ => rfl)
    simpa [Function.comp_def,partialSum,entry,lin] using hr.comp hn
  · have hm : Tendsto (fun X : ℝ => mass ⌊(0:ℝ)⌋₊ ⌊X⌋₊) atTop atTop := by
      simpa [Function.comp_def] using prefix_mass_tendsto.comp tendsto_nat_floor_atTop
    have hr := elliott_log hGRH ha one_pos (j:=j) hs (U:=fun _ : ℝ => 0) (V:=fun X => X)
      (eventually_ge_atTop 0) hm (fun _ => g) (fun _ _ => 1) (fun _ => hg) (fun _ => hw)
      (fun _ => rfl)
    have eq : ∀ N : ℕ, Ioc 0 N = Icc 1 N := by
      intro N; ext i; simp [Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero]
    simpa [logMean,logSum,mass,eq,entry,lin] using hr

end
end AffineElliott
end
