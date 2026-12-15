module

public import AffineElliott.HaarSampling
public import AffineElliott.TameLog

/-! # The joint Haar formula for all bounded-conductor arithmetic rows -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open MeasureTheory
variable {ι G : Type} [Fintype ι] [Fintype G] {K : Set (ι → ℝ)} {u : G → ι → ℤ}
    {L : G → Parallel} {M d : ℕ} {α B δ x : ℝ} {X : ℕ → ℝ}
    {S : ℕ → SiteData L} {E : ℕ → FitData L} {w : ℕ → (ι → ZMod M) → ℂ}
    {Z : ℕ → ℝ} {Ψ : ℕ → (ι → ℝ) → ℂ}
variable [NeZero M]

theorem parallel_samples (h : Geometry K u) (hX : Tendsto X atTop atTop)
    (hw : BoundedWeight w) (hΨ : Waves K Ψ)
    (hz : Tendsto Z atTop atTop) (ht : ∀ᶠ i in atTop, Z i ≤ splitScale (X i) 1)
    (he : ∀ᶠ i in atTop, ∀ j r, ((E i j r).q:ℝ) ≤ B) (S : ℕ → SiteData L) :
    Tendsto (fun i => sample K u (w i) (Ψ i) (arith L (S i) (E i) (Z i)) (X i) -
      (∫ y in K, Ψ i y) * jointHaar L u (S i) (E i) (Z i) (w i)) atTop (𝓝 0) := by
  let D i := arith L (S i) (E i) (Z i)
  let value := fun i => (∫ y in K, Ψ i y) * jointHaar L u (S i) (E i) (Z i) (w i)
  have hlarge : ∀ᶠ i : ℕ in atTop, ∃ y : ℝ, (i:ℝ) ≤ y ∧ Z i ≤ splitScale y 1 ∧
      dist (sample K u (w i) (Ψ i) (D i) y) (value i) < 1/((i:ℝ)+1) := by
    filter_upwards [he,hz.eventually_ge_atTop B,hz.eventually_ge_atTop 0,hw,hΨ.regular]
      with i hi hb h₀ hw' hψ
    have he' : Within L (E i) (Z i) := ⟨h₀,fun j r => (hi j r).trans hb⟩
    have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hlim := sample_limit h hw' hψ he' (S i) hn
    obtain ⟨n,hn'⟩ := ((hn.eventually_ge_atTop (i:ℝ)).and
      (((split_grows one_pos).comp hn).eventually_ge_atTop (Z i) |>.and
      (Metric.tendsto_nhds.mp hlim _ (by positivity : 0 < 1/((i:ℝ)+1))))).exists
    exact ⟨n,hn'⟩
  obtain ⟨Y,hY⟩ := eventual_choice hlarge
  have hy := tendsto_atTop_mono' _ (hY.mono fun _ hi => hi.1) tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun i => sample K u (w i) (Ψ i) (D i) (Y i) - value i) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact hY.mono fun i hi => by rw [← dist_eq_norm]; exact hi.2.2.le
  have ha (j) : Approx X Y (fun i => D i j) :=
    finite_approx (L j).forms hX hy hz (ht.and (hY.mono fun _ hi => hi.2.1))
      (c:=fun i => E i j) (B:=B) (he.mono fun _ hi => hi j) (fun i => S i j)
  have hh := paired_product h.body hX hy h.independent h.positive (g:=D) ha (NeZero.pos M)
    (hΨ.test h.body hw X) (hΨ.test h.body hw Y) (weigh_supported ..) (weigh_supported ..)
  have h₁ : Tendsto (fun i => sample K u (w i) (Ψ i) (D i) (X i) -
      sample K u (w i) (Ψ i) (D i) (Y i)) atTop (𝓝 0) := hh
  simpa only [sub_add_sub_cancel,zero_add] using h₁.add hd

end Directions

end
end AffineElliott
end
