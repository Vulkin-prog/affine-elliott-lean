module

public import AffineElliott.PrimeRepair

/-! # Transferring a detected twist through prime dilation errors -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla (Signal)
open Chowla.Ladder (R)
open Chowla.Terminal (rate rate_pos rate_nat_pow rate_atTop tendsto_log_R)
variable {x y D : ℝ} {A : ℕ} {σ : Signal}

theorem short_window_upper (hx : 1 < x) (hy : 0 < y) (h : |log y - log x| ≤ A * R x) :
    y ≤ x*(log x)^A := by
  have hp := zero_lt_one.trans hx
  have hl := log_pos hx
  apply (log_le_log_iff hy (by positivity)).mp
  rw [log_mul hp.ne' (by positivity),log_pow]
  exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h)

theorem recover_twist (hx : 1 < x) (hl : 1 ≤ log x)
    (hr : 2 * rate x A ≤ rate x (A+1))
    (hb : DilationBudget σ D (x*(log x)^(A+1)) (1 / rate x (A+1)))
    (hw : LargeTwistAt x (repaired σ D) A) :
    LargeTwistAt x σ (A+1) := by
  obtain ⟨q,hq,hq',χ,t,ht,y,hy,hy',h⟩ := hw
  have hu := pow_le_pow_right₀ hl (Nat.le_succ A)
  have hv := (short_window_upper hx hy hy').trans
    (mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ x))
  have htr := hb.twists (one_div_pos.mpr (rate_pos ..)).le χ t hy.le hv
  have hR : 0 ≤ R x := log_nonneg hl
  refine ⟨q,hq,hq'.trans hu,χ,t,ht.trans (pow_le_pow_right₀ hx.le (Nat.le_succ A)),y,hy,
    hy'.trans (mul_le_mul_of_nonneg_right (by simp) hR),?_⟩
  by_contra! hsmall
  have h₁ := (le_div_iff₀ (rate_pos ..)).mpr hsmall
  have h₂ : ‖prefixTwist (repaired σ D) χ t y‖ * rate x A ≤ y := calc
    _ ≤ (y / rate x (A+1) + y * (1 / rate x (A+1))) * rate x A :=
      mul_le_mul_of_nonneg_right (htr.trans (add_le_add_left h₁ _)) (rate_pos ..).le
    _ = y * (2 * rate x A) / rate x (A+1) := by ring
    _ ≤ y := (div_le_iff₀ (rate_pos ..)).mpr (mul_le_mul_of_nonneg_left hr hy.le)
  exact h.not_ge h₂

theorem double_rate {A : ℕ} (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop, 2 * rate x A ≤ rate x (A+1) := by
  filter_upwards [(rate_atTop A hA).eventually_ge_atTop 2, tendsto_log_R.eventually_ge_atTop 2]
    with x hr hx
  have hu : ((2:ℕ):ℝ) ≤ log (R x) := by simpa using hx
  have h := rate_nat_pow hu (by linarith) A
  nlinarith [rate_pos x A]

end
end AffineElliott
end
