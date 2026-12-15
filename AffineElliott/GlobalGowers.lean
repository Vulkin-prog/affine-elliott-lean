module

public import AffineElliott.LocalHeights
public import AffineElliott.AsymptoticFormula

/-! # The simultaneous inverse implication for a large global Gowers norm -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH

def dyadSize (X : ℝ) := (closedDyad X).card

def globalGowers (s : ℕ) (f : ℕ → ℂ) (Y : ℝ) :=
  blockGowers s f ⌈Y⌉₊ (dyadSize Y)

theorem dyadSize_lower {Y : ℝ} (hy : 4 ≤ Y) : Y/2 ≤ (dyadSize Y:ℝ) := by
  have h : (0:ℝ) ≤ Y := by linarith
  have hi : IntervalPoints Y (2*Y) (closedDyad Y) := by
    refine ⟨(closedDyad_inScale h).2, fun n hl hu => mem_Icc.mpr
      ⟨Nat.ceil_le.mpr hl.le, Nat.le_floor hu.le⟩⟩
  have hh := count_endpoints h le_rfl le_rfl (by linarith) hi
  unfold dyadSize
  linarith [(abs_le.mp hh).1]

theorem dyadSize_pos {Y : ℝ} (hy : 4 ≤ Y) : 0 < dyadSize Y :=
  Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by linarith) (dyadSize_lower hy))

theorem closedDyad_eq {Y : ℝ} (hy : 4 ≤ Y) :
    closedDyad Y = Ico ⌈Y⌉₊ (⌈Y⌉₊ + dyadSize Y) := by
  have h := dyadSize_pos hy
  unfold dyadSize closedDyad at *
  rw [Nat.card_Icc] at h ⊢
  ext n
  rw [mem_Icc,mem_Ico]
  omega

theorem dyadSize_top : Tendsto dyadSize atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (2*(n:ℝ))] with Y hy hn
  exact Nat.cast_le (α:=ℝ) |>.mp (le_trans (by linarith) (dyadSize_lower hy))

theorem dyad_global_le {Y : ℝ} {f : ℕ → ℂ} {H : ℕ} {C : ℝ}
    (hy : 4 ≤ Y) (hH : H ≤ dyadSize Y) (hC : 0 ≤ C) (d : ℕ)
    (hf : ∀ n, ‖f n‖ ≤ 2) :
    Y/2 * globalGowers (d+1) f Y ≤ maxTotal Y H C (blockGowers (d+1) f) := by
  apply le_trans (mul_le_mul_of_nonneg_right (dyadSize_lower hy) (blockGowers_nonneg _ _ _ _))
  rw [dyadSize,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  apply localSup_ge (by norm_num : (0:ℝ) ≤ 2)
    (fun a m _ => blockGowers_le_two d a m fun n _ => hf n)
  refine ⟨dyadSize_pos hy,hH,(closedDyad_eq hy).symm.subset, x, ?_,?_⟩
  · exact (closedDyad_eq hy).subset hx
  simp [mul_nonneg hC]

theorem UniformSmall.global {X : ℕ → ℝ} {H : ℕ → ℕ} {C : ℝ} {d : ℕ} {V : ℕ → ℕ → ℂ}
    (h : UniformSmall X H C d V) (hX : Tendsto X atTop atTop)
    (hH : ∀ᶠ i in atTop, H i ≤ dyadSize (X i)) (hC : 0 ≤ C)
    (hb : ∀ᶠ i in atTop, ∀ n, ‖V i n‖ ≤ 2) :
    Tendsto (fun i => globalGowers (d+1) (V i) (X i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε/4) (by positivity),hX.eventually_ge_atTop 4,hH,hb] with i hi hx hh hv
  rw [dist_zero_right,Real.norm_of_nonneg (show 0 ≤ globalGowers (d+1) (V i) (X i) from blockGowers_nonneg _ _ _ _)]
  have he := (dyad_global_le hx hh hC d hv).trans ((le_abs_self _).trans hi)
  exact lt_of_mul_lt_mul_left (by linarith [mul_pos (show 0 < X i by linarith) hε] :
    X i/2 * globalGowers (d+1) (V i) (X i) < X i/2 * ε) (by linarith)

variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ : ℝ}

/-- First conclusion of Theorem 7.1. -/
theorem global_inverse (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (d : ℕ) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ Y : ℝ in atTop, ∀ s : Fin k → GeneralSite,
      (∀ j, (s j).admissible Y α) → ∀ w : ℕ → ℂ, Weight M w →
        δ ≤ globalGowers (d+1) (markedRow a b s w) Y →
        Simultaneous (beta a b) (fun j => (s j).f) (fun j => (s j).cutoff) Y K := by
  obtain ⟨K,hK,h⟩ := local_inverse hGRH ha hM hα hu 1 d (half_pos hδ)
  have hk := zero_le_one.trans hK
  have hle : K ≤ K * 2^(d+1) := le_mul_of_one_le_right hk (one_le_pow₀ (by norm_num))
  refine ⟨K*2^(d+1),hK.trans hle,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (2*K)]
    with Y hy hy' s hs w hw hl
  have hh := dyadSize_lower hy
  have hs' := h Y (dyadSize Y) (by linarith) (by linarith) le_rfl s hs w hw
  have he := dyad_global_le hy le_rfl zero_le_one d
    (fun n => (markedRow_bound (s:=s) (hw) a b n).trans (by norm_num))
  obtain ⟨c,hc,ht,_⟩ := hs' (le_trans (by
    rw [div_mul_eq_mul_div,mul_comm,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left hl (by linarith)) he)
  have hh' : Y/dyadSize Y ≤ 2 := (div_le_iff₀ (by linarith : 0 < (dyadSize Y:ℝ))).mpr (by linarith)
  refine ⟨fun j => (c j).t,ht.enlarge (by linarith) ?_, fun j =>
    ⟨(c j).q,(c j).pos,(hc j).1.trans hle,(c j).χ,(c j).primitive,(hc j).2.trans hle⟩⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (div_nonneg (by linarith) (Nat.cast_nonneg _)) hh' _) hk

theorem global_replacement (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    {A ε : ℝ} (hA : 1 ≤ A) (he : 2*ε < fitCost α) (d : ℕ) (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ s : Fin k → GeneralSite, (∀ j, (s j).admissible Y α) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ c : Fin k → Candidate,
        (∀ j, (c j).matchesSite (s j) Y A ε) →
        globalGowers (d+1) (fun n => markedRow a b s w n - modelRow a b Y α s c w n) Y ≤ δ := by
  by_contra h
  have bad (i : ℕ) : ∃ Y : ℝ, i ≤ Y ∧ ∃ s : Fin k → GeneralSite, (∀ j, (s j).admissible Y α) ∧
      ∃ w : ℕ → ℂ, Weight M w ∧ ∃ c : Fin k → Candidate, (∀ j, (c j).matchesSite (s j) Y A ε) ∧
        δ < globalGowers (d+1) (fun n => markedRow a b s w n - modelRow a b Y α s c w n) Y := by
    by_contra! he'
    exact h (eventually_atTop.mpr ⟨i,he'⟩)
  choose X hx s hs w hw c hc hl using bad
  have hX : Tendsto X atTop atTop := tendsto_atTop_mono hx tendsto_natCast_atTop_atTop
  have hv := replacement_separated hGRH ha hM hα hu hA he hX hw
    (Eventually.of_forall hs) (Eventually.of_forall hc) (formGap_spec a b)
  let V := fun i n => markedRow a b (s i) (w i) n - modelRow a b (X i) α (s i) (c i) (w i) n
  have hb : ∀ᶠ i in atTop, ∀ n, ‖V i n‖ ≤ 2 := by
    filter_upwards [hX.eventually_gt_atTop 0,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1]
      with i hy hlog n
    exact (norm_sub_le _ _).trans ((add_le_add (markedRow_bound (hw i) a b n)
      (modelRow_bound (hw i) hy hα hlog (hs i) (c i) a b n)).trans_eq (by norm_num))
  have hu' := separated_local_gowers hX (dyadSize_top.comp hX) 1 d hb hv
  have hg := UniformSmall.global hu' hX (Eventually.of_forall fun _ => le_rfl) zero_le_one hb
  obtain ⟨i,hi⟩ := (hg.eventually_le_const hδ).exists
  exact (hl i).not_ge hi

/-- Final assertion of Theorem 7.1. The second clause is the zero-model case. -/
theorem global_model (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (d : ℕ) (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ s : Fin k → GeneralSite, (∀ j, (s j).admissible Y α) →
      ∀ w : ℕ → ℂ, Weight M w →
      (∀ c : Fin k → Candidate, (∀ j, (c j).standard (s j) k Y α) →
        globalGowers (d+1) (fun n => markedRow a b s w n - modelRow a b Y α s c w n) Y ≤ δ) ∧
      ((∃ j, ¬∃ c : Candidate, c.standard (s j) k Y α) →
        globalGowers (d+1) (markedRow a b s w) Y ≤ δ) := by
  obtain ⟨K,hK,hi⟩ := global_inverse hGRH ha hM hα hu d hδ
  have hr := global_replacement hGRH ha hM hα hu
    (show 1 ≤ (k:ℝ)+1 by simp) (show 2*(fitCost α/4) < fitCost α by linarith [fitCost_pos hα]) d hδ
  filter_upwards [hr,hi,standard_choice ha hα hK,tendsto_log_atTop.eventually_ge_atTop 1]
    with Y hy hi' hc hl s hs w hw
  refine ⟨fun c he => hy s hs w hw c (fun j => (he j).matches hl),?_⟩
  rintro ⟨j,hj⟩
  exact le_of_not_gt fun he => hj (hc s (hi' s hs w hw he.le) j)

end
end AffineElliott
end
