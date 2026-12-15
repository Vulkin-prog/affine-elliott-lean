module

public import AffineElliott.ArrayScales
public import Chowla.Ladder.Terminal
public import Chowla.Ladder.ThetaGRH

/-! # Uniform lifting of complex local tests along arbitrary arrays -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla (Signal)
open Chowla.Ladder (Spot R arrays)
open Chowla.Levels (Waves)

variable {X Y : ℕ → ℝ} {s : ℕ → Signal} {W : Waves} {H Z : ℕ → ℕ} {c : ℝ}

/-- Comparability is enough to transport all the uniform estimates at once. -/
theorem arrays_comparable
    (h : Tendsto (fun i => (⟨s i,X i⟩ : Spot)) atTop arrays)
    {C : ℝ} (hc : 1 ≤ C) (hy : ∀ᶠ i in atTop, X i/C ≤ Y i ∧ Y i ≤ C*X i) :
    Tendsto (fun i => (⟨s i,Y i⟩ : Spot)) atTop arrays := by
  have hx : Tendsto X atTop atTop := Chowla.Ladder.base_large.comp h
  have hc' := zero_lt_one.trans_le hc
  apply tendsto_iff_forall_eventually_mem.mpr
  intro U hU
  have he := Chowla.Ladder.shift_arrays_range (show ∀ᶠ d in arrays, d ∈ U from hU) 1 hc'
  filter_upwards [h.eventually he,hx.eventually (nearby_logs 1),hy,
    hx.eventually_gt_atTop C,
    (Chowla.Ladder.R_tendsto.comp hx).eventually_ge_atTop (log C)]
    with i hi hn hyi hl hr
  have hy' : 1 < Y i := ((one_lt_div hc').mpr hl).trans_le hyi.1
  have h₁ := zero_lt_one.trans hy'
  have h₂ := hc'.trans hl
  have h₃ := Real.log_le_log (div_pos h₂ hc') hyi.1
  have h₄ := Real.log_le_log h₁ hyi.2
  rw [log_div h₂.ne' hc'.ne'] at h₃
  rw [log_mul hc'.ne' h₂.ne'] at h₄
  change log C ≤ R (X i) at hr
  have hd : |log (Y i)-log (X i)| ≤ 1 * R (X i) := by
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨_,_,hu⟩ := hn (Y i) hy' (by simpa using hd)
  exact hi _ hyi.1 hu hd

/-- Numerical form of the local conclusion. The maximum over all interval
cuts is taken separately for each start. The upper length condition is H ≤ Z. -/
def BlockMean (σ : Signal) (W : Waves) (Z H : ℕ) :=
  @Chowla.Ladder.mean σ W Z H

/-- The length argument of Section 10, with the three remaining inputs on
the wave family explicitly quantified. It allows varying signals and bases. -/
theorem blocks_of_marked
    (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hn : Chowla.Raise.WaveNets W) (ha : Chowla.Raise.LargeApprox W c)
    (hm : Chowla.Ladder.Marked W) (hc : 0 < c) (hc' : c < 1)
    (h : ArrayControl X s)
    {C : ℝ} (hC : 1 ≤ C) (hz : ∀ᶠ i in atTop, X i / C ≤ Z i ∧ (Z i:ℝ) ≤ C * X i)
    (hh : Tendsto H atTop atTop) (hle : ∀ᶠ i in atTop, H i ≤ Z i) :
    Tendsto (fun i => BlockMean (s i) W (Z i) (H i)) atTop (𝓝 0) := by
  have hd := arrays_comparable (Y := fun i => Z i) (tendsto_arrays h) hC hz
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨D,hD⟩ := Chowla.Ladder.local_of_marked
    (Chowla.Ladder.theta_of_grh hGRH) hn ha hm hc hc'
    (fun _ h _ hz => W.rotate _ hz h) (show 0 < ε/2 by positivity)
  filter_upwards [hd.eventually hD,hh.eventually_ge_atTop D,hle] with i hi hl hu
  have h0 : 0 ≤ BlockMean (s i) W (Z i) (H i) :=
    @Chowla.Ladder.mean_nonneg (s i) W _ _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg h0]
  exact (hi _ _ rfl hl hu).trans_lt (by linarith)

end
end AffineElliott
end
