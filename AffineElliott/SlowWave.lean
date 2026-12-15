module

public import AffineElliott.AbelCubes
public import AffineElliott.NoProgression

/-! # Cancellation against bounded-period weights and a resonant logarithmic phase -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M d : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ}
    {X : ℕ → ℝ} {s : ℕ → GeneralSite} {o : ℕ → Option Candidate} {K B : ℝ}
    {t : ℕ → Fin (k+1) → ℝ} {w : ℕ → ℕ → ℂ}

/-- Includes the unfitted site when its bounded-height tests escape
every fixed box, and half the subtraction error for a supplied fit. -/
def SlowTest (X : ℕ → ℝ) (s : ℕ → GeneralSite) (o : ℕ → Option Candidate) (K : ℝ) :=
  ∀ A : ℝ, ∀ᶠ i in atTop, A ≤ (s i).cutoff ∧ (s i).cutoff ≤ X i ∧
    SingleChoice (s i).f (s i).cutoff A K (o i)

theorem SlowTest.grows (h : SlowTest X s o K) :
    Tendsto (fun i => (s i).cutoff) atTop atTop :=
  tendsto_atTop.mpr fun A => (h A).mono fun _ hi => hi.1

theorem SlowTest.disk (h : SlowTest X s o K) :
    ∀ᶠ i in atTop, ∀ n, ‖(s i).testOne (X i) (o i) n‖ ≤ 1 := by
  filter_upwards [h 1,(tendsto_log_atTop.comp h.grows).eventually_ge_atTop 1] with i hi hl
  have hy := zero_lt_one.trans_le hi.1
  exact (s i).testOne_disk (hy.trans_le hi.2.1) (slow_split_le hl hy) _

theorem SlowTest.wave (h : SlowTest X s o K) (ha : Forms a b) (hB : 0 ≤ B)
    (hM : 0 < M) (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i))
    (ht : ∀ᶠ i in atTop, Resonance (beta a b) (t i) (X i) B) (d : ℕ) :
    CubeSmall X d (fun i n => wave (logPhase a b (t i)) n *
      Stretch.readAt (a 0) (b 0) ((s i).testOne (X i) (o i)) (w i) n) := by
  let R := slopeCost (beta a b) 0 * (↑(k+1:ℕ)*B)
  have hR : 0 ≤ R := mul_nonneg (slopeCost_nonneg ..) (by positivity)
  apply CubeSmall.of_bound
  intro δ hδ
  have hδ' : 0 < δ/(2*R+1) := by positivity
  obtain ⟨A,hA⟩ := (Stretch.front_bound (ha.2.1 0) (b 0) hM d K hδ').exists
  filter_upwards [ht,h A,hX.eventually_ge_atTop 4,
    hX.eventually_ge_atTop (2*shiftRadius (beta a b))] with i hi hs hx hx'
  have hx₁ : 1 ≤ X i := by linarith
  have hx₀ := zero_lt_one.trans_le hx₁
  have hf := hA (X i) (s i) (o i) hs.1 hs.2.1 hs.2.2 _ (hw i)
  have hd (n) (hn : n ∈ Ico ⌈X i⌉₊ (⌈X i⌉₊+dyadSize (X i))) :=
    log_increments ha hx₁ hx' hi n ((closedDyad_eq hx).symm.subset hn)
  refine (Stretch.abel (w:=fun n => AffineElliott.wave (logPhase a b (t i)) n)
    (div_nonneg hR hx₀.le) (fun u hu => (hf u hu).le) (fun _ => (wave_norm ..).le) hd).trans ?_
  have he : dyadSize (X i) * (R/X i) ≤ 2*R :=
    (mul_le_mul_of_nonneg_right (closedDyad_card hx₁) (div_nonneg hR hx₀.le)).trans_eq
      (by field_simp)
  exact (mul_le_mul_of_nonneg_right (add_le_add he le_rfl) hδ'.le).trans_eq
    (mul_div_cancel₀ _ (by positivity))

theorem CubeSmall.approx {V : ℕ → ℕ → ℂ} (hX : Tendsto X atTop atTop)
    (hb : ∀ᶠ i in atTop, ∀ n, ‖V i n‖ ≤ 1)
    (h : ∀ ε : ℝ, 0 < ε → ∃ U : ℕ → ℕ → ℂ, CubeSmall X d U ∧
      ∀ᶠ i in atTop, (∀ n, ‖U i n‖ ≤ 1) ∧
      ∑ n ∈ closedDyad (X i), ‖V i n - U i n‖ ≤ ε*X i) : CubeSmall X d V := by
  apply of_bound
  intro δ hδ
  have h₁ : 0 < δ/4 := by positivity
  obtain ⟨U,hU,h'⟩ := h _ (signalCost_pos d h₁)
  filter_upwards [h',hb,hU.bound (half_pos hδ),hX.eventually_ge_atTop 4] with i hi hv hu hx
  let F n := (V i n - U i n)/2
  have hf (n) : ‖F n‖ ≤ 1 := Paired.sub_half (hv n) (hi.1 n)
  have he : globalGowers (d+1) F (X i) ≤ δ/4 := by
    apply globalGowers_from_mass hx hf h₁
    refine (sum_le_sum ?_).trans hi.2
    intro n _
    apply (pow_le_of_le_one (norm_nonneg _) (hf n) (by positivity)).trans
    unfold F
    rw [norm_div,Complex.norm_ofNat]
    exact div_le_self (norm_nonneg _) (by norm_num)
  have eq : V i = fun n => 2 * F n + U i n := by funext n;unfold F;ring
  rw [eq]
  refine (blockGowers_add _ _ _ _ _).trans ?_
  rw [blockGowers_scale,Complex.norm_ofNat]
  unfold globalGowers at he hu
  linarith

end
end AffineElliott
end
