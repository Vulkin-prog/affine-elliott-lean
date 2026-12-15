module

public import AffineElliott.ArithmeticBand
public import AffineElliott.LocalCapture
public import AffineElliott.FormulaCells

/-! # Uniform removal of a moving prime band in model correlations -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {X : ℕ → ℝ} {W : ℕ → ℕ} {w : ℕ → ℕ → ℂ} {α A : ℝ}
    {c : ℕ → Fin k → Candidate}

def siteKernel (s : GeneralSite) (c : Candidate) (z : ℝ) :=
  positivePart (s.model z c.H)

def siteScalar (s : GeneralSite) (c : Candidate) (W : ℕ) (z : ℝ) :=
  bandScalar W z (ratio s.f c.H)

theorem siteScalar_bound (s : GeneralSite) (c : Candidate) (W : ℕ) (z : ℝ) :
    ‖siteScalar s c W z‖ ≤ 1 := bandScalar_bound (s.mult.ratio c.phase) W z

theorem siteKernel_bound (s : GeneralSite) (c : Candidate) (z : ℝ) (n : ℕ) :
    ‖siteKernel s c z n‖ ≤ 1 := positivePart_bound (s.model_disk z c).2.1 n

def modelIntegral (a : Fin k → ℕ) (b : Fin k → ℤ) (c : Fin k → Candidate) (Y : ℝ) :=
  cellIntegral (logPhase a b (fun j => (c j).t)) (closedDyad Y)

theorem kernel_asymptotic (ha : Forms a b) (hM : 0 < M) (hu : α ≤ 1)
    (hA : 1 ≤ A) (hX : Tendsto X atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hc : ∀ᶠ i in atTop, ∀ j, (c i j).inBox (X i) A)
    (s : ℕ → Fin k → GeneralSite) {z : ℕ → ℝ}
    (hz : ∀ᶠ i in atTop, z i ≤ splitScale (X i) α ∧ ∀ j, ((c i j).q:ℝ) ≤ z i) :
    negligible X fun i =>
      joint a b (fun j => siteKernel (s i j) (c i j) (z i)) (w i) (closedDyad (X i)) -
      generalArithmetic a b M (s i) (c i) (w i) (z i) * modelIntegral a b (c i) (X i) := by
  intro δ hδ
  obtain ⟨η,hη,h⟩ := log_short ha A hA
  filter_upwards [hX.eventually h,hX.eventually (short_transfer ha hM hu A hη hδ),
    hX.eventually_ge_atTop (formSize a b),hX.eventually_ge_atTop 1,hc,hz]
    with i hv he hx hx' hi hi'
  have hI := closedDyad_inScale (zero_le_one.trans hx')
  let t := fun j => (c i j).t
  have hp := lin_in_scale ha hx hI
  have hh : joint a b (fun j => siteKernel (s i j) (c i j) (z i)) (w i) (closedDyad (X i)) =
      joint a b (fun j => positivePart ((s i j).finitePart (c i j) (z i)))
        (fun n => w i n * wave (logPhase a b t) n) (closedDyad (X i)) := by
    refine sum_congr rfl fun n hn => ?_
    have hpos (j) := (mem_Ioc.mp (hp n hn j)).1
    simp only [siteKernel, positivePart, logWave_integer t hpos, fun j => (hpos j).ne',
      ite_false,GeneralSite.assemble,prod_mul_distrib,t]
    ring
  have hm (j) : MatchesAbove (c i j).χ ((s i j).finitePart (c i j) (z i))
      (splitScale (X i) α) := by
    have h := (s i j).finite_match (c i j) (hi'.2 j)
    exact ⟨h.1,fun p hp h' => h.2 p hp (hi'.1.trans_lt h')⟩
  rw [hh]
  exact he (w i) _ (hw i) (fun _ => (wave_norm _ _).le) _ hI _
    ((cellIntegral_bound _ _).trans (closedDyad_card hx')) (hv t (fun j => (hi j).2) _ hI)
    _ (fun j => (c i j).pos) (fun j => (hi j).1) _ _ hm _
    (general_arithmetic_residue ha hM (hw i) (s i) hi'.2)

theorem arithmetic_band_compare (ha : Forms a b) (hM : 0 < M)
    {w : ℕ → ℂ} (hw : Weight M w) {W : ℕ} {z : ℝ} {c : Fin k → Candidate}
    (hm : M ≤ W) (hz : (W:ℝ) ≤ z) (hq : ∀ j, (c j).q ≤ W)
    (hr : ∀ p : ℕ, W < p → p.Prime → SimpleRoots a b p) (s : Fin k → GeneralSite) :
    ‖generalArithmetic a b M s c w z -
      (∏ j, siteScalar (s j) (c j) W z) * generalArithmetic a b M s c w W‖ ≤
        2 * capBandCost a b W W := by
  have h1 := arithmetic_band ha hM hw hm hz hq hr s W
  have h2 := arithmetic_band ha hM hw hm le_rfl hq hr s W
  simp [bandScalar,primeBand] at h2
  rw [mul_comm (∏ j, siteScalar (s j) (c j) W z)]
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  rw [two_mul]
  refine add_le_add h1 ?_
  change ‖_ * (∏ j, siteScalar (s j) (c j) W z) - _‖ ≤ _
  rw [← sub_mul,norm_mul,norm_sub_rev]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (prod_unit_bound fun _ _ => siteScalar_bound _ _ _ _)).trans h2

theorem joint_model_band (ha : Forms a b) (hM : 0 < M) (hu : α ≤ 1) (hA : 1 ≤ A)
    (hX : Tendsto X atTop atTop) (hW : Tendsto W atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hc : ∀ᶠ i in atTop, ∀ j, (c i j).inBox (X i) A)
    (hz : ∀ᶠ i in atTop, W i ≤ splitScale (X i) α ∧ ∀ j, (c i j).q ≤ W i)
    (s : ℕ → Fin k → GeneralSite) :
    negligible X fun i =>
      joint a b (fun j => siteKernel (s i j) (c i j) (splitScale (X i) α)) (w i) (closedDyad (X i)) -
      joint a b (fun j n => siteScalar (s i j) (c i j) (W i) (splitScale (X i) α) *
        siteKernel (s i j) (c i j) (W i) n) (w i) (closedDyad (X i)) := by
  let z := fun i => splitScale (X i) α
  let P := fun i => ∏ j, siteScalar (s i j) (c i j) (W i) (z i)
  let G := fun i r => generalArithmetic a b M (s i) (c i) (w i) r
  let L := fun i => modelIntegral a b (c i) (X i)
  have h₁ := kernel_asymptotic ha hM hu hA hX hw hc s (z:=z)
    (hz.mono fun _ hi => ⟨le_rfl, fun j => (Nat.cast_le.mpr (hi.2 j)).trans hi.1⟩)
  have h₂ := kernel_asymptotic ha hM hu hA hX hw hc s (z:=fun i => W i)
    (hz.mono fun _ hi => ⟨hi.1, fun j => Nat.cast_le.mpr (hi.2 j)⟩)
  have hP (i) : ‖P i‖ ≤ 1 := prod_unit_bound fun _ _ => siteScalar_bound _ _ _ _
  have h₃ : negligible X fun i => (G i (z i) - P i * G i (W i)) * L i := by
    intro δ hδ
    obtain ⟨R,hR⟩ := eventually_atTop.mp (roots_eventually ha)
    filter_upwards [hz,hW.eventually_ge_atTop M,hW.eventually_ge_atTop R,hX.eventually_ge_atTop 1,
      (capBandCost_zero a b hW hW).eventually_le_const (by positivity : 0 < δ/4)]
      with i hi hm hr hx he
    have hh := arithmetic_band_compare ha hM (hw i) hm hi.1 hi.2
      (fun _ h => hR _ (hr.trans h.le)) (s i)
    have hl : ‖L i‖ ≤ 2*X i := (cellIntegral_bound _ _).trans (closedDyad_card hx)
    rw [norm_mul]
    exact (mul_le_mul (hh.trans (mul_le_mul_of_nonneg_left he (by norm_num))) hl
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  apply (negligible_add (h₁.sub (h₂.mul_bound (Eventually.of_forall hP))) h₃).congr
  refine Eventually.of_forall fun i => ?_
  rw [joint_scalar a b (fun j => siteScalar (s i j) (c i j) (W i) (splitScale (X i) α))]
  dsimp only [P,G,L,z]
  ring

end
end AffineElliott
end
