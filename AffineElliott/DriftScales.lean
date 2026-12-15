module

public import AffineElliott.Far

/-! # The scales in the uniform subtraction estimate -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {X A α κ V : ℝ}

def splitScale (X α : ℝ) := exp ((log X)^(α/3))

def driftScale (X α : ℝ) := (log X)^(α/120)

def fitCost (α : ℝ) := (α/1000)^2

def subtractRate (α : ℝ) := fitCost α / 100

theorem scale_pow (hl : 0 < log X) (α : ℝ) :
    (driftScale X α)^120 = (log X)^α ∧ (driftScale X α)^40 = (log X)^(α/3) ∧
    (driftScale X α)^60 = (log X)^(α/2) := by
  simp only [driftScale,← rpow_mul_natCast hl.le]
  refine ⟨?_,?_,?_⟩ <;> congr 1 <;> norm_num <;> ring

theorem drift_scales (hα : 0 < α) (hκ : 0 < κ) (hk : 6*κ ≤ α/120) :
    ∀ᶠ X : ℝ in atTop, ∀ s : PhaseSite, s.admissible X α →
      DriftRange s X (splitScale X α) κ (driftScale X α) := by
  filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually_ge_atTop 1,mertens_twice,
    (log_power_grows (show 0 < α/120 by positivity)).eventually_ge_atTop 2] with X hx hl hm hv
  intro s had
  have hl₀ := zero_lt_one.trans_le hl
  obtain ⟨h₁,h₂,_⟩ := scale_pow hl₀ α
  have hg := (exp_pos _).trans_le had.1
  have hzy : splitScale X α ≤ s.cutoff :=
    (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hl (by linarith : α/3 ≤ α))).trans had.1
  have hz : 1 ≤ splitScale X α := one_le_exp_iff.mpr (rpow_nonneg hl₀.le _)
  have hy := log_le_log (exp_pos _) had.1
  rw [log_exp,← h₁] at hy
  refine ⟨hx,hv,hz.trans hzy,hy,hy.trans (log_le_log hg had.2),hz,hzy,
    by rw [splitScale,log_exp,h₂],hκ,hm _ had.2,?_⟩
  rw [driftScale,← le_log_iff_exp_le (by positivity),log_rpow hl₀]
  exact mul_le_mul_of_nonneg_right hk (log_nonneg hl)

theorem short_modulus (hA : 1 ≤ A) (hα : 0 < α) :
    ∀ᶠ X : ℝ in atTop, ∀ b : ℕ, 0 < b → (b:ℝ) ≤ (log X)^A →
      (b:ℝ) ≤ splitScale X α ∧ 1+log b ≤ driftScale X α := by
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1,loglog_grows.eventually_ge_atTop 1,
    loglog_power 1 (show 0 < α/120 by positivity) (1+A) (by linarith)] with X hl hr he
  rw [pow_one] at he
  intro b hb hb'
  have h := log_le_log (Nat.cast_pos.mpr hb) hb'
  rw [log_rpow (zero_lt_one.trans_le hl)] at h
  have h' : 1+log b ≤ driftScale X α := by unfold driftScale; linarith
  exact ⟨(log_le_iff_le_exp (Nat.cast_pos.mpr hb)).mp ((by linarith : log b ≤ driftScale X α).trans
    (rpow_le_rpow_of_exponent_le hl (by linarith))),h'⟩

theorem polylog_budget {L : ℝ} (hl : 2000 ≤ L) :
    (3 + (400+(2*L)^8)*(2*L))*L ≤ L^11 := by
  have hl₁ : 1 ≤ L := by linarith
  have hl₀ := zero_lt_one.trans_le hl₁
  calc
    _ = 3*L + 800*L^2 + 512*L^10 := by ring
    _ ≤ 1315 * L^10 := by
      linarith [le_self_pow₀ hl₁ (show 10 ≠ 0 by decide),
        pow_le_pow_right₀ hl₁ (by decide : 2 ≤ 10)]
    _ ≤ _ := by rw [pow_succ L 10,mul_comm]; gcongr; linarith

theorem frequency_room (hA : 1 ≤ A) (hα : 0 < α) :
    ∀ᶠ X : ℝ in atTop, ∀ x : ℝ, |log x-log X| ≤ A*(log (log X))^2 →
      |log x-log X| ≤ (driftScale X α)^60/4 ∧
      ∀ y : ℝ, 1 ≤ y → y ≤ X → ∀ t : ℝ, |t| ≤ 400+(2*log X)^8 →
        (3+|t| * log x)*log y ≤ exp ((driftScale X α)^60) := by
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 2000,
    loglog_power 2 (show 0 < α/2 by positivity) (4*A) (by linarith),
    loglog_power 2 (show (0:ℝ) < 1 by norm_num) A (by linarith),
    loglog_power 1 (show 0 < α/2 by positivity) 11 (by norm_num)] with X hl h₁ h₂ h₃
  have h₀ : 0 < log X := by linarith
  rw [rpow_one] at h₂
  rw [pow_one] at h₃
  intro x he
  rw [(scale_pow h₀ α).2.2]
  refine ⟨by linarith,?_⟩
  intro y hy hyX t ht
  have hlx : 0 ≤ log x := by linarith [(abs_le.mp he).1]
  have hux : log x ≤ 2 * log X := by linarith [(abs_le.mp he).2]
  have hy' := log_nonneg hy
  have hly := log_le_log (zero_lt_one.trans_le hy) hyX
  calc
    _ ≤ (3+(400+(2*log X)^8)*(2*log X))*log X := by gcongr
    _ ≤ _ := polylog_budget hl
    _ ≤ _ := by
      rw [← log_le_iff_le_exp (by positivity),log_pow]
      norm_num
      exact h₃

end
end AffineElliott
end
