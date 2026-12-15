module

public import AffineElliott.Candidate
public import AffineElliott.WideSeparation

/-! # A fixed size inverse estimate with bounded frequency correction -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {α γ C δ : ℝ} {f : ℕ → ℂ}

theorem level_one (χ : DirichletCharacter ℂ 1) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    twist χ t n = arch t n := by
  rw [twist,← arch_eq hn,Subsingleton.elim (n:ZMod 1) 1,map_one,one_mul]

theorem level_one_distance (χ : DirichletCharacter ℂ 1) (t : ℝ) (f : ℕ → ℂ) (x : ℝ) :
    distSq f (twist χ t) x = distSq f (arch t) x := by
  exact sum_congr rfl fun p hp => by rw [level_one χ t (mem_filter.mp hp).2.pos]

theorem fixed_mean_inverse (hα : 0 < α) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, exp ((log X)^α) ≤ y → y ≤ X →
    ∀ f B : ℕ → ℂ, CompleteDisk f → (∀ n, 0 < n → ‖B n‖ ≤ 1) →
    δ ≤ ‖tmean 0 X (marked y f B)‖ →
    ∃ t : ℝ, |t| ≤ X ∧ distSq f (arch t) y ≤ C := by
  obtain ⟨U,hU,hu,he⟩ := ((eventually_ge_atTop (2:ℝ)).and
    ((eventually_gt_atTop (264/δ)).and single_inverse)).exists
  have hU' : 0 < U := by linarith
  have h₀ : 264/U < δ := (div_lt_iff₀ hU').mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hu)
  refine ⟨7*log U,mul_nonneg (by norm_num) (log_nonneg (by linarith)),?_⟩
  filter_upwards [endpoint_growth,(log_power_grows hα).eventually_ge_atTop (U^8),
    tendsto_log_atTop.eventually_ge_atTop 2,eventually_ge_atTop 1] with X hg hX hl hx
  intro y hy hyX f B hf hB hm
  have hx' := zero_lt_one.trans_le hx
  obtain ⟨hN,hl'⟩ := log_floor_lower hx
  have hL : 0 < log X := by linarith
  have hy' : 1 ≤ y := (one_le_exp_iff.mpr (rpow_nonneg hL.le _)).trans hy
  have h₁ := log_le_log (exp_pos _) hy
  rw [log_exp] at h₁
  have h₂ := div_le_div₀ hL.le (log_le_log (zero_lt_one.trans_le hy') hyX)
    (by norm_num : (0:ℝ) < 2) hU
  have h₃ : 264 / U * ⌊X⌋₊ <
      ‖∑ n ∈ Ioc 0 ⌊X⌋₊, marked y f B n * twist (1 : DirichletCharacter ℂ 1) 0 n‖ := by
    have e : (∑ n ∈ Ioc 0 ⌊X⌋₊, marked y f B n * twist (1 : DirichletCharacter ℂ 1) 0 n) =
        ∑ n ∈ Ioc 0 ⌊X⌋₊, marked y f B n := by
      refine sum_congr rfl fun n hn => ?_
      rw [level_one _ _ (mem_Ioc.mp hn).1]
      simp [arch]
    rw [e]
    rw [tmean_zero,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx',
      le_div_iff₀ hx'] at hm
    exact (mul_lt_mul_of_pos_right h₀ (Nat.cast_pos.mpr hN)).trans_le
      ((mul_le_mul_of_nonneg_left (Nat.floor_le hx'.le) hδ.le).trans hm)
  obtain ⟨t,ht,hd⟩ := he y _ hy' (hX.trans h₁) hN (by linarith) f B hf hB 1 1 0 h₃
  rw [level_one_distance,sub_zero] at hd
  have hl₀ := log_nonneg (show (1:ℝ) ≤ ⌊X⌋₊ by exact_mod_cast hN)
  exact ⟨t,ht.trans ((pow_le_pow_left₀ hl₀ (by
    linarith [log_le_log (Nat.cast_pos.mpr hN) (Nat.floor_le hx'.le)] : log ⌊X⌋₊ ≤ 2*log X) _).trans hg),hd⟩

/-- If the fitted function is identically one on the low primes, separation
shrinks the height from any power of the logarithm to an absolute constant. -/
theorem pin_correction (hGRH : DirichletLNonvanishingRightOfHalf)
    (hγ : 0 < γ) (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ z y : ℝ, exp ((log X)^γ) ≤ z → z ≤ y → y ≤ X →
    ∀ f : ℕ → ℂ, CompleteDisk f → (∀ p ∈ primes z, f p = 1) →
    ∀ t : ℝ, |t| ≤ X → distSq f (arch t) y ≤ C → |t| < 400 := by
  filter_upwards [polynomial_separation hGRH le_rfl hγ,eventually_ge_atTop 1,
    loglog_grows.eventually_ge_atTop (C/(γ/16))] with X h hx hl
  intro z y hz hy hyX f hf hf' t ht hd
  have h₁ : distSq f (twist (1 : DirichletCharacter ℂ 1) 0) z = 0 := by
    rw [level_one_distance,distSq]
    exact sum_eq_zero (fun p hp => by simp [hf' p hp,arch])
  rw [← level_one_distance (1 : DirichletCharacter ℂ 1)] at hd
  have h₂ := (distance_mono hf.disk _ _ hy).trans hd
  have h₃ : C ≤ γ/16 * log (log X) := by
    rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hl
  have e := h z hz (hy.trans hyX) f f hf hf (fun _ _ => rfl) 1 1
    (by simpa using hx) (by simpa using hx) 1 1 0 t (by simp; linarith)
    (by simpa using ht) (by rw [h₁,zero_add]; exact h₂.trans h₃)
  simpa using e.2

end
end AffineElliott
end
