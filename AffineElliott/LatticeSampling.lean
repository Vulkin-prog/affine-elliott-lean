module

public import AffineElliott.LatticeCells

/-! # Lattice sampling with varying profiles and null boundaries -/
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

/-- The lattice values track the real profile at the same residue.
Both functions can depend on the index of the sequence. -/
def Tracks (X : ℕ → ℝ) (U : ℕ → (ι → ℤ) → ℂ)
    (F : ℕ → (ι → ZMod q) → (ι → ℝ) → ℂ) :=
  ∀ᵐ z : ι → ℝ, ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ∀ p : ℕ → ι → ℤ,
    Tendsto (fun i => scaled (X (k i)) (p i)) atTop (𝓝 z) →
    Tendsto (fun i => U (k i) (p i) - F (k i) (reduce q (p i)) z) atTop (𝓝 0)

def majorant (ι : Type) [Fintype ι] (B C : ℝ) :=
  (Metric.closedBall (0 : ι → ℝ) B).indicator (fun _ => C)

theorem majorant_int (ι : Type) [Fintype ι] (B C : ℝ) : Integrable (majorant ι B C) :=
  (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const measure_closedBall_lt_top.ne)

theorem majorant_le {F : (ι → ℝ) → ℂ} (hC : 0 ≤ C) (hu : ∀ z, ‖F z‖ ≤ C)
    (hb : ∀ z, F z ≠ 0 → ‖z‖ ≤ B) (z : ι → ℝ) : ‖F z‖ ≤ majorant ι B C z := by
  by_cases he : F z = 0
  · rw [he,norm_zero]
    exact Set.indicator_nonneg (fun _ _ => hC) _
  have hz : z ∈ Metric.closedBall (0 : ι → ℝ) B := by simpa using hb z he
  rw [majorant,Set.indicator_of_mem hz]
  exact hu z

/-- Integrate the grid error against one residue class. A source divided
by the real scale carries a small, exact normalization factor. -/
theorem tile_limit [NeZero q] (hX : Tendsto X atTop atTop) (ht : Tracks X U F)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : ∀ᶠ i in atTop, Confined (X i) B (U i) ∧ ∀ p, ‖U i p‖ ≤ C)
    (hv : ∀ᶠ i in atTop, ∀ r, Measurable (F i r) ∧
      (∀ z, ‖F i r z‖ ≤ C) ∧ (∀ z, F i r z ≠ 0 → ‖z‖ ≤ B))
    (r : ι → ZMod q) :
    Tendsto (fun i => (∫ z, tileValue (X i) r (U i) z) - ∫ z, F i r z) atTop (𝓝 0) := by
  let D := fun i z => tileValue (X i) r (U i) z - F i r z
  have hi : ∀ᶠ i in atTop, Integrable (tileValue (X i) r (U i)) ∧ Integrable (F i r) := by
    filter_upwards [hX.eventually_ge_atTop 1,hu,hv] with i hx h h'
    exact ⟨tileValue_integrable r hx (h.1.finite (zero_lt_one.trans_le hx) hB),
      (majorant_int ι B C).mono' (h' r).1.aestronglyMeasurable
        (Eventually.of_forall (majorant_le hC (h' r).2.1 (h' r).2.2))⟩
  have hb : ∀ᶠ i in atTop, ∀ᵐ z, ‖D i z‖ ≤ majorant ι (2*B+1) C z + majorant ι B C z := by
    filter_upwards [hX.eventually_ge_atTop q,hu,hv] with i hx h h'
    exact Eventually.of_forall fun z => (norm_sub_le _ _).trans (add_le_add
      (tile_bound r hx hB h.1 h.2 hC z) (majorant_le hC (h' r).2.1 (h' r).2.2 z))
  have hl : ∀ᵐ z, Tendsto (fun i => D i z) atTop (𝓝 0) := by
    filter_upwards [ht] with z hz
    let p := fun i => residuePoint ⌊X i⌋₊ r z
    have h₁ := hz id tendsto_id p (grid_limit hX r z)
    simp only [id_eq,p,reduce_residue] at h₁
    have h₂ := (((ratio_limit.comp hX).pow (Fintype.card ι)).sub_const 1)
    rw [one_pow,sub_self] at h₂
    have h₃ : Tendsto (fun i => ((floorRatio (X i))^Fintype.card ι-1) * U i (p i))
        atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have h' := h₂.norm.mul_const C
      rw [norm_zero,zero_mul] at h'
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h'
      filter_upwards [hu] with i h
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h.2 _) (norm_nonneg _)
    have h := h₃.add h₁
    rw [zero_add] at h
    exact h.congr fun i => by simp only [D,tileValue,p]; ring
  have h := tendsto_integral_filter_of_dominated_convergence (F:=D) (f:=fun _ => 0)
    (fun z => majorant ι (2*B+1) C z + majorant ι B C z)
    (hi.mono fun _ h => (h.1.sub h.2).aestronglyMeasurable) hb
    ((majorant_int ι _ _).add (majorant_int ι _ _)) hl
  rw [integral_zero] at h
  exact h.congr' (hi.mono fun _ h => integral_sub h.1 h.2)

theorem sampling [NeZero q] (hX : Tendsto X atTop atTop) (ht : Tracks X U F)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : ∀ᶠ i in atTop, Confined (X i) B (U i) ∧ ∀ p, ‖U i p‖ ≤ C)
    (hv : ∀ᶠ i in atTop, ∀ r, Measurable (F i r) ∧
      (∀ z, ‖F i r z‖ ≤ C) ∧ (∀ z, F i r z ≠ 0 → ‖z‖ ≤ B)) :
    Tendsto (fun i => latticeMean (X i) (U i) - realMean q (F i)) atTop (𝓝 0) := by
  have h := (tendsto_finsetSum univ (fun r _ => tile_limit hX ht hB hC hu hv r)).div_const
    ((q:ℂ)^Fintype.card ι)
  rw [sum_const_zero,zero_div] at h
  apply h.congr'
  filter_upwards [hu,hX.eventually_ge_atTop 1] with i hi hx
  rw [quadrature q hx (hi.1.finite (zero_lt_one.trans_le hx) hB),realMean,realMean,
    sum_sub_distrib,sub_div]

theorem lattice_zero (hX : Tendsto X atTop atTop) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : ∀ᶠ i in atTop, Confined (X i) B (U i) ∧ ∀ p, ‖U i p‖ ≤ C)
    (hl : ∀ᵐ z : ι → ℝ, ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ∀ p : ℕ → ι → ℤ,
      Tendsto (fun i => scaled (X (k i)) (p i)) atTop (𝓝 z) →
      Tendsto (fun i => U (k i) (p i)) atTop (𝓝 0)) :
    Tendsto (fun i => latticeMean (X i) (U i)) atTop (𝓝 0) := by
  have ht : Tracks (q:=1) X U (fun _ _ _ => 0) := by
    filter_upwards [hl] with z hz k hk p hp
    simpa only [sub_zero] using hz k hk p hp
  simpa [realMean] using sampling hX ht hB hC hu
    (Eventually.of_forall fun i r => ⟨measurable_const,fun z => by simpa using hC,
      fun _ h => False.elim (h rfl)⟩)

end Directions

end
end AffineElliott
end
