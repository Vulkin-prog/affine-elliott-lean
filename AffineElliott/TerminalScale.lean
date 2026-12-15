module

public import AffineElliott.ArrayScales
public import Chowla.Archimedean.Margins

/-! # Keeping the same row on the full range of terminal bases -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla (Signal)
open Chowla.Ladder (R)
variable {X Z : ℕ → ℝ} {s : ℕ → Signal} {C γ c : ℝ}

/-- The wider logarithmic neighborhood allowed in §10. -/
def Near (X Z : ℕ → ℝ) (C : ℝ) :=
  ∀ᶠ i in atTop, 1 < Z i ∧ |log (Z i) - log (X i)| ≤ C * (R (X i))^2

theorem Near.logs (h : Near X Z C) (hx : Tendsto X atTop atTop) :
    ∀ᶠ i in atTop, log (X i) / 2 ≤ log (Z i) ∧ log (Z i) ≤ 2*log (X i) ∧
      R (X i) / 2 ≤ R (Z i) ∧ R (Z i) ≤ 2 * R (X i) := by
  filter_upwards [h,hx.eventually (Chowla.Terminal.length_room (2*C)),
    (Chowla.Ladder.R_tendsto.comp hx).eventually_ge_atTop 2,hx.eventually_gt_atTop 1]
    with i hi hh hr h₀
  change 2 ≤ R (X i) at hr
  have hd := abs_le.mp hi.2
  have hl : log (X i) / 2 ≤ log (Z i) := by linarith
  have hu : log (Z i) ≤ 2*log (X i) := by linarith
  have h₁ := log_le_log (half_pos (log_pos h₀)) hl
  have h₂ := log_le_log (log_pos hi.1) hu
  rw [log_div (log_pos h₀).ne' (by norm_num)] at h₁
  rw [log_mul (by norm_num) (log_pos h₀).ne'] at h₂
  unfold R at *
  have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  exact ⟨hl,hu,by linarith,by linarith⟩

theorem Near.large (h : Near X Z C) (hx : Tendsto X atTop atTop) : Tendsto Z atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [h,h.logs hx,(tendsto_log_atTop.comp hx).eventually_ge_atTop (2*b)]
    with i hi he hb
  change 2*b ≤ log (X i) at hb
  linarith [Real.log_le_self (zero_le_one.trans hi.1.le),he.1]

theorem Near.primes (h : Near X Z C) (hx : Tendsto X atTop atTop)
    (hγ : 0 < γ) (hp : PrimeAction X s γ) : PrimeAction Z s (γ/2) := by
  filter_upwards [h,h.logs hx,hp,hx.eventually_gt_atTop 1] with i hi he ha hx'
  intro p hpr hle
  apply ha p hpr
  apply hle.trans
  apply exp_le_exp.mpr
  rw [rpow_def_of_pos (log_pos hi.1),rpow_def_of_pos (log_pos hx')]
  exact exp_le_exp.mpr (by
    have := mul_le_mul_of_nonneg_right he.2.2.2 hγ.le
    unfold R at this
    linarith)

theorem Near.savings (h : Near X Z C) (hx : Tendsto X atTop atTop)
    (hc : 0 < c) (ht : TwistSavings X s c) : TwistSavings Z s c := by
  intro A hA
  have ha := zero_lt_one.trans_le hA
  let B := 4*A+|C|
  have hB : 1 ≤ B := by unfold B; linarith [abs_nonneg C]
  obtain ⟨L,hL,hmain⟩ := ht B hB
  refine ⟨L*(2:ℝ)^c,by positivity,?_⟩
  filter_upwards [h,h.logs hx,hmain,hx.eventually_gt_atTop 1,
    (Chowla.Ladder.R_tendsto.comp hx).eventually_ge_atTop 1] with i hi he hm hx' hr
  change 1 ≤ R (X i) at hr
  intro q hq hmq χ t htt y hy hxy
  have h₀ := zero_lt_one.trans hx'
  have h₁ := zero_lt_one.trans hi.1
  have h₂ := log_pos hx'
  have h₃ := log_pos hi.1
  have hh : 2*A ≤ B := by unfold B; linarith [abs_nonneg C]
  have hq' : (q:ℝ) ≤ (log (X i))^B := by
    apply hmq.trans
    rw [rpow_def_of_pos h₃,rpow_def_of_pos h₂]
    apply exp_le_exp.mpr
    change R (Z i) * A ≤ R (X i) * B
    linarith [mul_le_mul_of_nonneg_left hh (zero_le_one.trans hr),
      mul_le_mul_of_nonneg_right he.2.2.2 ha.le]
  have ht' : |t| ≤ X i ^ B := by
    apply htt.trans
    rw [rpow_def_of_pos h₁,rpow_def_of_pos h₀]
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left hh h₂.le,mul_le_mul_of_nonneg_right he.2.1 ha.le]
  have hdist : |log y - log (X i)| ≤ B * R (X i)^2 := by
    apply (abs_sub_le _ (log (Z i)) _).trans
    have hu : R (Z i)^2 ≤ (2*R (X i))^2 :=
      pow_le_pow_left₀ ((by positivity : 0 ≤ R (X i) / 2).trans he.2.2.1) he.2.2.2 _
    unfold B
    linarith [hi.2,mul_le_mul_of_nonneg_left hu ha.le,
      mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg (R (X i)))]
  refine (hm q hq' χ t ht' y hy hdist).trans ?_
  have hg := Real.rpow_le_rpow h₃.le he.2.1 hc.le
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) h₂.le] at hg
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hg (mul_pos hL hy).le]

theorem Near.control (h : Near X Z C) (hs : ArrayControl X s) : ArrayControl Z s := by
  obtain ⟨hx,⟨γ,hγ,hp⟩,c,hc,ht⟩ := hs
  exact ⟨h.large hx,⟨γ/2,half_pos hγ,h.primes hx hγ hp⟩,c,hc,h.savings hx hc ht⟩

end LastBlock

end
end AffineElliott
end
