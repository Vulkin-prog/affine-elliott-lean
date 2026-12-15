module

public import AffineElliott.JointResidue

/-! # Convergence of the full joint Haar average via valuation truncation -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open MeasureTheory
variable {ι G : Type} [Fintype ι] [Fintype G] {K : Set (ι → ℝ)} {u : G → ι → ℤ}
    {M q : ℕ} {x z : ℝ} {X : ℕ → ℝ} {w : (ι → ZMod M) → ℂ} {φ : (ι → ℝ) → ℂ}
    {L : G → Parallel} {s : SiteData L} {e : FitData L} {f : G → ℕ → ℂ}
variable [NeZero M]

theorem capped_limit (h : Geometry K u) (hw : ∀ r, ‖w r‖ ≤ 1)
    (hφ : Regular K φ) (he : Within L e z) (s : SiteData L) (hX : Tendsto X atTop atTop)
    (d : ℕ) :
    Tendsto (fun i => sample K u w φ (capped L s e z d) (X i)) atTop
      (𝓝 ((∫ y in K, φ y) * jointResidue L u s e z w d)) := by
  let _ : NeZero (M * capModulus 1 ⌊z⌋₊ d) :=
    ⟨(Nat.mul_pos (NeZero.pos M) (capModulus_pos one_pos _ _)).ne'⟩
  exact quotient_limit (dvd_mul_right M _) h hw hφ (capped_weight he s M d) hX

theorem joint_limits (h : Geometry K u) (hw : ∀ r, ‖w r‖ ≤ 1)
    (hφ : Regular K φ) (he : Within L e z) (s : SiteData L) (hX : Tendsto X atTop atTop) :
    ∃ c : ℂ, Tendsto (fun d => (∫ y in K, φ y) * jointResidue L u s e z w d) atTop (𝓝 c) ∧
      Tendsto (fun i => sample K u w φ (arith L s e z) (X i)) atTop (𝓝 c) := by
  refine ⟨_,sample_limits (p:=fun d i => sample K u w φ (capped L s e z d) (X i))
    (capped_limit h hw hφ he s hX) ?_⟩
  intro J N hJ hN
  have hg : OnDisk (fun i => capped L s e z (J i)) :=
    Eventually.of_forall fun i j => (capped_weight he s M (J i) j).2
  have hg' : OnDisk (fun _ => arith L s e z) := Eventually.of_forall fun _ => arith_disk L s e z
  have hy := hX.comp hN
  have hc := avg_change h.body hy (NeZero.pos M)
    (hφ.waves.test h.body (w:=fun _ => w) (Eventually.of_forall fun _ => hw) _)
    (weigh_supported ..) h.independent h.positive hg hg'
    (fun j => quiet_cap (L j).forms hy he.1 (he.2 j) (s j) hJ)
  simp only [dist_eq_norm]
  exact tendsto_zero_iff_norm_tendsto_zero.mp hc

theorem joint_converges (h : Geometry K u) (hw : ∀ r, ‖w r‖ ≤ 1)
    (he : Within L e z) (s : SiteData L) :
    Tendsto (jointResidue L u s e z w) atTop (𝓝 (jointHaar L u s e z w)) := by
  have hφ : Regular K (fun _ => 1) :=
    ⟨measurable_const,fun _ => norm_one.le,fun _ _ => continuousAt_const⟩
  obtain ⟨c,hc,_⟩ := joint_limits h hw hφ he s tendsto_natCast_atTop_atTop
  have hv : (∫ _y in K, (1:ℂ)) ≠ 0 := by
    simpa using (show (volume.real K:ℂ) ≠ 0 from by exact_mod_cast h.body.volume_pos.ne')
  apply tendsto_nhds_limUnder
  refine ⟨c / (∫ _y in K, (1:ℂ)),?_⟩
  simpa only [mul_div_cancel_left₀ _ hv] using hc.div_const (∫ _y in K, (1:ℂ))

theorem sample_limit (h : Geometry K u) (hw : ∀ r, ‖w r‖ ≤ 1)
    (hφ : Regular K φ) (he : Within L e z) (s : SiteData L) (hX : Tendsto X atTop atTop) :
    Tendsto (fun i => sample K u w φ (arith L s e z) (X i))
      atTop (𝓝 ((∫ y in K, φ y) * jointHaar L u s e z w)) := by
  obtain ⟨c,hc,hh⟩ := joint_limits h hw hφ he s hX
  rwa [← tendsto_nhds_unique hc ((joint_converges h hw he s).const_mul (∫ y in K, φ y))]

end Directions

end
end AffineElliott
end
