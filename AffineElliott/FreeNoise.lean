module

public import AffineElliott.SlowArithmetic
public import AffineElliott.ProfileSelection
public import AffineElliott.FlatSites

/-! # The free residual test against a whole resonant tail -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M d : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ}
    {X : ℕ → ℝ} {s : ℕ → GeneralSite} {o : ℕ → Option Candidate} {K B : ℝ}
    {t : ℕ → Fin (k+1) → ℝ} {w : ℕ → ℕ → ℂ}
variable {c : ℕ → Fin k → Candidate} {u : ℕ → ℝ} {α A Q : ℝ} {S : ℕ → Fin k → GeneralSite}

theorem SlowTest.reduced (h : SlowTest X s o K) (ha : Forms a b) (hB : 0 ≤ B)
    (hM : 0 < M) (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i))
    (ht : ∀ᶠ i in atTop, Resonance (beta a b) (tailHeights (u i) (c i)) (X i) B)
    {W : ℕ} (hq : ∀ᶠ i in atTop, ∀ j, (c i j).q ≤ W)
    (S : ℕ → Fin k → GeneralSite) (z : ℕ → ℝ) (d : ℕ) :
    CubeSmall X d (fun i n => modulated (s i) (X i) (o i) (u i) (lin (a 0) (b 0) n) *
      Paired.tailRow a b (fun j => reducedKernel (S i j) (c i j) W (z i)) (w i) n) := by
  apply ((h.kernels ha hB hM hX hw ht hq S d).scale zero_lt_one
    (Eventually.of_forall fun i => bandProduct_bound (S i) (c i) W (z i))).congr hX
  refine Eventually.of_forall fun i n _ => ?_
  simp only [Paired.tailRow,siteRow,bandProduct,reducedKernel,prod_mul_distrib]
  ring

/-- The comparison for growing bands and the cancellation for each
fixed band are combined by choosing a slowly growing cutoff. -/
theorem SlowTest.tail (h : SlowTest X s o K) (ha : Forms a b) (hB : 0 ≤ B)
    (hM : 0 < M) (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i))
    (ht : ∀ᶠ i in atTop, Resonance (beta a b) (tailHeights (u i) (c i)) (X i) B)
    (hA : 1 ≤ A) (hc : ∀ᶠ i in atTop, ∀ j, (c i j).inBox (X i) A)
    (hq : ∀ᶠ i in atTop, ∀ j, ((c i j).q:ℝ) ≤ Q)
    {z : ℕ → ℝ} (hz : Tendsto z atTop atTop)
    (he : ∀ᶠ i in atTop, z i ≤ splitScale (X i) (1/2))
    (S : ℕ → Fin k → GeneralSite) (d : ℕ) :
    CubeSmall X d (fun i n => modulated (s i) (X i) (o i) (u i) (lin (a 0) (b 0) n) *
      Paired.tailRow a b (fun j => siteKernel (S i j) (c i j) (z i)) (w i) n) := by
  let D i := modulated (s i) (X i) (o i) (u i)
  let F i := Paired.tailRow a b (fun j => siteKernel (S i j) (c i j) (z i)) (w i)
  let G (W i : ℕ) := Paired.tailRow a b (fun j =>
    reducedKernel (S i j) (c i j) W (z i)) (w i)
  apply CubeSmall.of_bound
  intro δ hδ
  have h₁ : ∀ᶠ W : ℕ in atTop, ∀ᶠ i in atTop,
      (W:ℝ) ≤ z i ∧ (∀ j, (c i j).q ≤ W) ∧
      globalGowers (d+1) (fun n => D i (lin (a 0) (b 0) n)*G W i n) (X i) < δ/2 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop Q] with W hW
    have hq' : ∀ᶠ i in atTop, ∀ j, (c i j).q ≤ W :=
      hq.mono fun i hi j => Nat.cast_le.mp ((hi j).trans hW)
    exact (hz.eventually_ge_atTop W).and (hq'.and
      ((h.reduced ha hB hM hX hw ht hq' S z d).bound (half_pos hδ)))
  obtain ⟨W,hW,hW'⟩ := slow_selection h₁
  have hz' : ∀ᶠ i in atTop, W i ≤ splitScale (X i) (1/2) ∧
      ∀ j, (c i j).q ≤ W i ∧ (W i:ℝ) ≤ z i ∧ z i ≤ splitScale (X i) (1/2) := by
    filter_upwards [he,hW'] with i hi hw'
    exact ⟨hw'.1.trans hi,fun j => ⟨hw'.2.1 j,hw'.1,hi⟩⟩
  have hv := Paired.free_band (z:=fun i _ => z i) ha hM hA hX hW hw
    (h.modulated_disk u) (h.modulated_rule u) hc hz' S d
  filter_upwards [hW',hv.bound (half_pos hδ)] with i hi hi'
  have h₂ := blockGowers_add d
    (fun n => D i (lin (a 0) (b 0) n)*(F i n-G (W i) i n))
    (fun n => D i (lin (a 0) (b 0) n)*G (W i) i n) ⌈X i⌉₊ (dyadSize (X i))
  simp only [mul_sub,sub_add_cancel] at h₂
  apply h₂.trans
  have he' : globalGowers (d+1)
      (fun n => D i (lin (a 0) (b 0) n)*(F i n-G (W i) i n)) (X i) < δ/2 := hi'
  simp only [mul_sub] at he'
  exact (add_le_add he'.le hi.2.2.le).trans_eq (add_halves _)

theorem SlowTest.models (h : SlowTest X s o K) (ha : Forms a b) (hB : 0 ≤ B)
    (hM : 0 < M) (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i))
    (ht : ∀ᶠ i in atTop, Resonance (beta a b) (tailHeights (u i) (c i)) (X i) B)
    (hA : 1 ≤ A) (hc : ∀ᶠ i in atTop, ∀ j, (c i j).inBox (X i) A)
    (hq : ∀ᶠ i in atTop, ∀ j, ((c i j).q:ℝ) ≤ Q)
    (hα : 0 < α) (hu : α ≤ 1/2)
    (hs : ∀ᶠ i in atTop, ∀ j, (S i j).admissible (X i) α) (d : ℕ) :
    CubeSmall X d (fun i n => modulated (s i) (X i) (o i) (u i) (lin (a 0) (b 0) n) *
      Paired.tailRow a b (fun j => modelSite (X i) α (S i j) (c i j)) (w i) n) := by
  have he : ∀ᶠ i in atTop, splitScale (X i) α ≤ splitScale (X i) (1/2) := by
    filter_upwards [(tendsto_log_atTop.comp hX).eventually_ge_atTop 1] with i hi
    exact exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hi (by linarith : α/3 ≤ (1/2:ℝ)/3))
  have hb : ∀ᶠ i in atTop, ‖ampProduct (X i) α (S i) (c i)‖ ≤ 1 := by
    filter_upwards [hs,hX.eventually_gt_atTop 0,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1]
      with i hi hx hl
    exact ampProduct_bound hx hα hl hi _
  apply ((h.tail ha hB hM hX hw ht hA hc hq ((split_grows hα).comp hX) he S d).scale
    zero_lt_one hb).congr hX
  refine Eventually.of_forall fun i n _ => ?_
  simp only [ampProduct,Paired.tailRow,siteRow,modelSite,GeneralSite.approx,siteKernel,
    prod_mul_distrib,Function.comp_apply]
  ring

end
end AffineElliott
end
