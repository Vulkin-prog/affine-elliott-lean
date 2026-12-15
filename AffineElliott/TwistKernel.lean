module

public import AffineElliott.Halasz
public import AffineElliott.PrimeIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A scalable main term for power sums -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory intervalIntegral
variable {x y : ℝ}

/-- The mean of the continuous phase up to a positive endpoint. -/
def waveAverage (t x : ℝ) := powerPhase t x / ((t:ℂ)*Complex.I+1)

theorem power_exp (t : ℝ) (hx : 0 < x) :
    powerPhase t x = Complex.exp ((↑(t*log x):ℂ) * Complex.I) := by
  rw [powerPhase,Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
    ← Complex.ofReal_log hx.le,Complex.ofReal_mul]
  congr 1
  ring

theorem power_nat (t : ℝ) {n : ℕ} (hn : 0 < n) : powerPhase t n = arch t n :=
  power_exp t (Nat.cast_pos.mpr hn)

theorem power_mul (t : ℝ) (hx : 0 < x) (hy : 0 < y) :
    powerPhase t (x*y) = powerPhase t x * powerPhase t y := by
  rw [power_exp t (mul_pos hx hy),power_exp t hx,power_exp t hy,log_mul hx.ne' hy.ne',
    mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem wave_scale (t : ℝ) {d : ℕ} (hd : 0 < d) (hx : 0 < x) :
    arch t d * waveAverage t (x/d) = waveAverage t x := by
  have h : (0:ℝ) < d := Nat.cast_pos.mpr hd
  rw [waveAverage,← mul_div_assoc,← power_nat _ hd,← power_mul t h (by positivity),
    mul_div_cancel₀ _ h.ne']
  rfl

theorem wave_average_bound (t : ℝ) (hx : 0 < x) : ‖waveAverage t x‖ ≤ 1 := by
  have h : 1 ≤ ‖(t:ℂ)*Complex.I+1‖ := by
    simpa using Complex.re_le_norm ((t:ℂ)*Complex.I+1)
  rw [waveAverage,norm_div,powerPhase_norm t hx]
  exact one_div_le_one_div_of_le zero_lt_one h |>.trans (by norm_num)

theorem wave_zero (hx : 0 < x) : waveAverage 0 x = 1 := by
  simp [waveAverage,power_exp _ hx]

theorem wave_primitive (t : ℝ) (a : ℝ) (hx : 0 < x) :
    (∫ v in a..x, powerPhase t v) =
      (x:ℂ) * waveAverage t x - (a:ℂ)^((t:ℂ)*Complex.I+1)/((t:ℂ)*Complex.I+1) := by
  rw [powerPhase_integral,sub_div,Complex.cpow_add _ _
    (by exact_mod_cast hx.ne' : (x:ℂ) ≠ 0),Complex.cpow_one,waveAverage,powerPhase]
  ring

theorem power_difference (t : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    ‖powerPhase t y - powerPhase t x‖ ≤ |t| * (log y - log x) := by
  have hy := hx.trans_le hxy
  have he : powerPhase t y - powerPhase t x =
      (Complex.exp (Complex.I * (↑(t*(log y-log x)):ℂ)) - 1) * powerPhase t x := by
    rw [sub_mul,one_mul,power_exp t hx,power_exp t hy,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he,norm_mul,powerPhase_norm t hx,mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr (log_le_log hx hxy))]

theorem power_cell (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖arch t (n+1) - ∫ v in (n:ℝ)..↑(n+1:ℕ), powerPhase t v‖ ≤
      |t| * (log (n+1:ℕ)-log n) := by
  let y : ℝ := ↑(n+1:ℕ)
  have h : y = n+1 := by simp [y]
  have hl : (n:ℝ) ≤ y := by linarith
  have he : (∫ _ in (n:ℝ)..y, powerPhase t y) = arch t (n+1) := by
    rw [intervalIntegral.integral_const,show y - n = 1 by linarith,one_smul]
    exact power_nat t (Nat.succ_pos n)
  have hb : ∀ v ∈ Set.uIoc (n:ℝ) y, ‖powerPhase t y - powerPhase t v‖ ≤ |t| * (log y-log n) := by
    rw [Set.uIoc_of_le hl]
    intro v hv
    have hv' : (0:ℝ) < n := Nat.cast_pos.mpr hn
    exact (power_difference t (hv'.trans hv.1) hv.2).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (log_le_log hv' hv.1.le) _) (abs_nonneg _))
  rw [← he,← integral_sub (intervalIntegrable_const) (powerPhase_integrable _ _ _)]
  exact (norm_integral_le_of_norm_le_const hb).trans_eq (by
    rw [show (y - n : ℝ) = 1 by linarith,abs_one,mul_one])

theorem power_sum (t : ℝ) (hx : 1 ≤ x) :
    ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, arch t n) - (x:ℂ) * waveAverage t x‖ ≤ 3 + |t| * log x := by
  have hi (n : ℕ) (hn : 0 < n) :
      ‖(∑ j ∈ Ioc 0 n, arch t j) - ∫ v in (1:ℝ)..n, powerPhase t v‖ ≤ 1 + |t| * log n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : n = 0
      · simp [h,arch]
      have h₀ := Nat.pos_of_ne_zero h
      rw [sum_Ioc_succ_top (Nat.zero_le n),
        ← integral_add_adjacent_intervals (powerPhase_integrable t 1 n)
          (powerPhase_integrable t n (↑(n+1:ℕ))),add_sub_add_comm]
      exact (norm_add_le _ _).trans ((add_le_add (ih h₀) (power_cell t h₀)).trans_eq (by ring))
  have hN : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hP : 0 < (⌊x⌋₊:ℝ) := Nat.cast_pos.mpr hN
  have ha := Nat.floor_le (zero_le_one.trans hx)
  have hw := powerPhase_integral_norm t hP ha
  have hh : ‖∫ v in (⌊x⌋₊:ℝ)..x, powerPhase t v‖ ≤ 1 := hw.trans (by linarith [Nat.lt_floor_add_one x])
  have h₁ := wave_primitive t 1 (zero_lt_one.trans_le hx)
  rw [← integral_add_adjacent_intervals (powerPhase_integrable t 1 ⌊x⌋₊)
    (powerPhase_integrable t ⌊x⌋₊ x),Complex.ofReal_one,Complex.one_cpow] at h₁
  have h₂ : ‖1/((t:ℂ)*Complex.I+1)‖ ≤ 1 := by
    simpa [waveAverage,powerPhase] using wave_average_bound t (x:=1) zero_lt_one
  have h₃ := (hi _ hN).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (log_le_log hP ha) (abs_nonneg t)) (1:ℝ))
  rw [← sub_add_cancel ((x:ℂ)*waveAverage t x) (1/((t:ℂ)*Complex.I+1)),← h₁,
    ← sub_sub,← sub_sub]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add h₃ hh)) h₂).trans_eq (by ring))

end
end AffineElliott
end
