module

public import AffineElliott.LocalUniformity

/-! # Stability of maximal uniformity estimates under perturbations -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


theorem pairedBox_zero_steps (d : ℕ) (f : ℕ → ℂ) (x : ℕ) :
    ‖pairedBox (fun _ (_ : Unit) => 0) d f x‖ = ‖f x‖^(2^d) := by
  induction d generalizing f with
  | zero => simp [pairedBox]
  | succ d ih =>
    rw [pairedBox, pow_succ', pow_mul, sq]
    simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_unique, Fintype.card_unique,
      Nat.cast_one, div_one, ih, pairShift, add_zero, norm_mul, norm_star]

theorem blockGowers_mass (d : ℕ) {f : ℕ → ℂ} {L : ℝ} (hf : ∀ x, ‖f x‖ ≤ L)
    (a m : ℕ) (hm : 0 < m) :
    blockDensity d * blockGowers (d+1) f a m ^ (2^(d+1)) * (m:ℝ) ≤
      ∑ x ∈ Ico a (a+m), ‖f x‖^(2^(d+1)) := by
  have h := blockGowers_pairedBox (fun _ (_ : Unit) => 0) d hf a m hm
  have hz : boxWidth (fun _ (_ : Unit) => 0) (d+1) = 0 := by simp [boxWidth]
  rw [hz,Nat.cast_zero,mul_zero,zero_mul,add_zero] at h
  exact h.trans (sum_le_sum fun x _ => (Complex.re_le_norm _).trans_eq (pairedBox_zero_steps _ _ _))

def UniformSmall (X : ℕ → ℝ) (H : ℕ → ℕ) (C : ℝ) (d : ℕ) (V : ℕ → ℕ → ℂ) :=
  LocalSmall X H C (fun i => blockGowers (d+1) (V i))

variable {X : ℕ → ℝ} {H : ℕ → ℕ} {C : ℝ} {d : ℕ} {V U : ℕ → ℕ → ℂ}

theorem uniformSmall_of_mass (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hb : ∀ᶠ i in atTop, ∀ x, ‖V i x‖ ≤ 2)
    (hs : negligible X (fun i => ∑ x ∈ closedDyad (X i), ‖V i x‖)) :
    UniformSmall X H C d V := by
  apply localSmall_of_majorants hX hH (by norm_num : (0:ℝ) < 2)
    (hb.mono fun i hi a m _ _ => blockGowers_le_two d a m fun x _ => hi x)
  intro δ hδ
  let p := 2^(d+1) - 1
  have he : 2^(d+1) = p+1 := (Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))).symm
  refine ⟨blockDensity d * δ^(2^(d+1)),mul_pos (blockDensity_pos _) (by positivity),?_⟩
  intro η hη
  refine ⟨0,?_⟩
  filter_upwards [hb,hs (η/2^p) (by positivity)] with i hi hi'
  refine ⟨fun x => 2^p * ‖V i x‖,fun x => by positivity,?_,?_⟩
  · rw [← mul_sum]
    have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hi') (by positivity : 0 ≤ (2:ℝ)^p)
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : (2:ℝ)^p ≠ 0)] at hh
    exact hh
  intro a m hm _ hl
  rw [add_zero]
  apply le_trans _ ((blockGowers_mass d hi a m hm).trans _)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hl.le _) (blockDensity_pos d).le)
      (Nat.cast_nonneg _)
  refine sum_le_sum fun x _ => ?_
  rw [he,pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hi x) _) (norm_nonneg _)

theorem maxTotal_mono {Y : ℝ} {h : ℕ} {F G : ℕ → ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ a m, 0 < m → Ico a (a+m) ⊆ closedDyad Y → F a m ≤ G a m ∧ G a m ≤ L) :
    maxTotal Y h C F ≤ maxTotal Y h C G := by
  apply sum_le_sum
  intro x _
  have hh : ∀ a m, AdmissibleBlock (closedDyad Y) h C x a m → G a m ≤ L :=
    fun a m ha => (hb a m ha.1 ha.2.2.1).2
  exact localSup_le (localSup_nonneg hL hh)
    fun a m ha => (hb a m ha.1 ha.2.2.1).1.trans (localSup_ge hL hh ha)

theorem LocalSmall.mono {F G : ℕ → ℕ → ℕ → ℝ} {L : ℝ}
    (h : LocalSmall X H C G) (hL : 0 ≤ L)
    (hb : ∀ᶠ i in atTop, ∀ a m, 0 < m → Ico a (a+m) ⊆ closedDyad (X i) →
      F i a m ≤ G i a m ∧ G i a m ≤ L) : LocalSmall X H C F := by
  intro ε hε
  filter_upwards [h ε hε,hb] with i hi hh
  rw [Real.norm_of_nonneg (maxTotal_nonneg hL (fun a m hm ha =>
    (hh a m hm ha).1.trans (hh a m hm ha).2))]
  exact (maxTotal_mono hL hh).trans ((le_abs_self _).trans hi)

theorem UniformSmall.add (hu : UniformSmall X H C d U) (hv : UniformSmall X H C d V)
    (hb : ∀ᶠ i in atTop, ∀ x, ‖U i x‖ ≤ 2 ∧ ‖V i x‖ ≤ 2) :
    UniformSmall X H C d (fun i x => U i x + V i x) := by
  have h₀ := (by norm_num : (0:ℝ) ≤ 2)
  have h' := LocalSmall.add hu hv h₀ h₀ (hb.mono fun i hi a m _ _ =>
    ⟨blockGowers_le_two d a m fun x _ => (hi x).1, blockGowers_le_two d a m fun x _ => (hi x).2⟩)
  refine h'.mono (add_nonneg h₀ h₀) ?_
  filter_upwards [hb] with i hi a m _ _
  exact ⟨blockGowers_add _ _ _ _ _, add_le_add (blockGowers_le_two d a m fun x _ => (hi x).1)
    (blockGowers_le_two d a m fun x _ => (hi x).2)⟩

theorem UniformSmall.trans {F G J : ℕ → ℕ → ℂ}
    (h₁ : UniformSmall X H C d (fun i x => F i x - G i x))
    (h₂ : UniformSmall X H C d (fun i x => G i x - J i x))
    (hb : ∀ᶠ i in atTop, ∀ x, ‖F i x‖ ≤ 1 ∧ ‖G i x‖ ≤ 1 ∧ ‖J i x‖ ≤ 1) :
    UniformSmall X H C d (fun i x => F i x - J i x) := by
  have hh : ∀ᶠ i in atTop, ∀ x, ‖F i x - G i x‖ ≤ 2 ∧ ‖G i x - J i x‖ ≤ 2 := by
    filter_upwards [hb] with i hi x
    obtain ⟨hf,hg,hj⟩ := hi x
    exact ⟨(norm_sub_le _ _).trans (by linarith),(norm_sub_le _ _).trans (by linarith)⟩
  simpa only [sub_add_sub_cancel] using h₁.add h₂ hh

end
end AffineElliott
end
