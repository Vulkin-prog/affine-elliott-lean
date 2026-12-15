module

public import AffineElliott.ListJoint
public import AffineElliott.MaximalBlocks

/-! # A single small majorant suffices at every divergent minimum length -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


theorem closedDyad_inScale {Y : ℝ} (hY : 0 ≤ Y) : InScale Y (closedDyad Y) := by
  constructor
  · rw [closedDyad, coe_Icc]
    exact Set.ordConnected_Icc
  · intro n hn
    obtain ⟨h,h'⟩ := mem_Icc.mp hn
    exact ⟨Nat.ceil_le.mp h, (Nat.le_floor_iff (by positivity : 0 ≤ 2*Y)).mp h'⟩

theorem closedDyad_card {Y : ℝ} (hY : 1 ≤ Y) : ((closedDyad Y).card:ℝ) ≤ 2*Y :=
  InScale.card_le hY (closedDyad_inScale (by linarith))

def maxTotal (Y : ℝ) (h : ℕ) (C : ℝ) (f : ℕ → ℕ → ℝ) :=
  ∑ x ∈ closedDyad Y, localSup (closedDyad Y) h C f x

def LocalSmall (X : ℕ → ℝ) (H : ℕ → ℕ) (C : ℝ) (F : ℕ → ℕ → ℕ → ℝ) :=
  negligible X (fun i => maxTotal (X i) (H i) C (F i))

variable {X : ℕ → ℝ} {H : ℕ → ℕ} {C : ℝ} {F G : ℕ → ℕ → ℕ → ℝ} {L : ℝ}

theorem maxTotal_nonneg {Y : ℝ} {h : ℕ} {f : ℕ → ℕ → ℝ} (hL : 0 ≤ L)
    (hb : ∀ a m, 0 < m → Ico a (a+m) ⊆ closedDyad Y → f a m ≤ L) :
    0 ≤ maxTotal Y h C f :=
  sum_nonneg fun _ _ => localSup_nonneg hL fun a m ha => hb a m ha.1 ha.2.2.1

theorem LocalSmall.limit (hX : Tendsto X atTop atTop) (hF : LocalSmall X H C F) :
    Tendsto (fun i => maxTotal (X i) (H i) C (F i) / X i) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hX.eventually_gt_atTop 0, hF (ε/2) (by positivity)] with i hx hi
  rw [dist_zero_right, norm_div, Real.norm_of_nonneg hx.le, div_lt_iff₀ hx]
  nlinarith

theorem LocalSmall.add {K : ℝ} (hF : LocalSmall X H C F) (hG : LocalSmall X H C G)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hb : ∀ᶠ i in atTop, ∀ a m, 0 < m →
       Ico a (a+m) ⊆ closedDyad (X i) → F i a m ≤ L ∧ G i a m ≤ K) :
    LocalSmall X H C (fun i a m => F i a m + G i a m) := by
  intro ε hε
  filter_upwards [negligible_add hF hG ε hε, hb] with i hi hh
  refine le_trans ?_ hi
  rw [Real.norm_of_nonneg (maxTotal_nonneg (add_nonneg hL hK)
    (fun a m hm ha => add_le_add (hh a m hm ha).1 (hh a m hm ha).2))]
  apply le_trans _ (le_abs_self _)
  unfold maxTotal
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have h₁ : ∀ a m, AdmissibleBlock (closedDyad (X i)) (H i) C x a m → F i a m ≤ L :=
    fun a m ha => (hh a m ha.1 ha.2.2.1).1
  have h₂ : ∀ a m, AdmissibleBlock (closedDyad (X i)) (H i) C x a m → G i a m ≤ K :=
    fun a m ha => (hh a m ha.1 ha.2.2.1).2
  exact localSup_le (add_nonneg (localSup_nonneg hL h₁) (localSup_nonneg hK h₂))
    fun a m ha => add_le_add (localSup_ge hL h₁ ha) (localSup_ge hK h₂ ha)

/-- The function p and the boundary cost E may depend on the target
accuracy. Only the positive density μ must be fixed before this choice. -/
theorem localSmall_of_majorants (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hL : 0 < L) (hb : ∀ᶠ i in atTop, ∀ a m, 0 < m →
       Ico a (a+m) ⊆ closedDyad (X i) → F i a m ≤ L)
    (h : ∀ δ : ℝ, 0 < δ → ∃ μ : ℝ, 0 < μ ∧ ∀ η : ℝ, 0 < η → ∃ E : ℝ,
       ∀ᶠ i in atTop, ∃ p : ℕ → ℝ, (∀ t, 0 ≤ p t) ∧
         (∑ t ∈ closedDyad (X i), p t) ≤ η * X i ∧
         ∀ a m, 0 < m → Ico a (a+m) ⊆ closedDyad (X i) → δ < F i a m →
           μ*m ≤ (∑ t ∈ Ico a (a+m), p t) + E) :
    LocalSmall X H C F := by
  intro ε hε
  obtain ⟨μ,hμ,hmain⟩ := h (ε/4) (by positivity)
  let A := L * bandFactor C / (μ/2)
  have hA : 0 < A := div_pos (mul_pos hL (bandFactor_pos C)) (half_pos hμ)
  obtain ⟨E,hE⟩ := hmain (ε/2/A) (by positivity)
  have hh : Tendsto (fun i => (H i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hH
  filter_upwards [hE, hX.eventually_ge_atTop 1, hh.eventually_ge_atTop (E/(μ/2)), hb]
    with i hi hx hlen hbound
  obtain ⟨p,hp,hp',hp''⟩ := hi
  rw [Real.norm_of_nonneg (maxTotal_nonneg hL.le hbound)]
  have hlarge : ∀ x ∈ closedDyad (X i), ∀ a m, AdmissibleBlock (closedDyad (X i)) (H i) C x a m →
      ε/4 < F i a m → μ/2*m ≤ ∑ t ∈ Ico a (a+m), p t := by
    intro x _ a m hm hf
    have hl := (div_le_iff₀ (half_pos hμ)).mp (hlen.trans (Nat.cast_le.mpr hm.2.1))
    linarith [hp'' a m hm.1 hm.2.2.1 hf]
  refine (localSup_sum_bound (by positivity) hL.le (half_pos hμ) p hp
    (fun _ _ a m ha => hbound a m ha.1 ha.2.2.1) hlarge).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right (closedDyad_card hx) (by positivity : 0 ≤ ε/4)
  have h₂ := mul_le_mul_of_nonneg_left hp' hA.le
  rw [← mul_assoc, mul_div_cancel₀ _ hA.ne'] at h₂
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end
end AffineElliott
end
