module

public import AffineElliott.MiddleDrift

/-! # Centering at the original untwisted mean -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {x X y V t : ℝ} {B f g : ℕ → ℂ}

def center (X : ℝ) (g : ℕ → ℂ) (n : ℕ) := g n - tmean 0 X g * 1

theorem mean_center (X x t : ℝ) (g : ℕ → ℂ) :
    tmean t x (center X g) = tmean t x g - tmean 0 X g * tmean t x (fun _ => 1) :=
  tmean_sub t x _ g (fun _ => 1)

theorem center_bound (t : ℝ) (hx : 0 < x) (hX : 0 < X)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) : ‖tmean t x (center X g)‖ ≤ 2 := by
  rw [mean_center]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact (add_le_add (tmean_bound _ hx hg) ((mul_le_of_le_one_left (norm_nonneg _)
    (tmean_bound _ hX hg)).trans (tmean_bound _ hx (fun _ _ => norm_one.le)))).trans_eq (by norm_num)

theorem wave_approx (hv : 2 ≤ V) (hx : 0 < x) (hL : 2*V^60 ≤ log x)
    (hly : V^120 ≤ log y) (ht : (3+|t| * log x)*log y ≤ exp (V^60)) :
    ‖tmean t x (fun _ => 1) - waveAverage t x‖ ≤ 1/V^24 := by
  have hv₁ : 1 ≤ V := by linarith
  have hv₀ := zero_lt_one.trans_le hv₁
  have h₁ := one_le_pow₀ hv₁ (n:=60)
  have h₂ := (one_le_pow₀ hv₁ (n:=120)).trans hly
  have hx' : 0 ≤ log x := by linarith
  have h₃ : 3+|t| * log x ≤ exp (V^60) :=
    (le_mul_of_one_le_right (by positivity) h₂).trans ht
  have h₄ : V^24 ≤ exp (V^60) := (pow_le_pow_right₀ hv₁ (by decide : 24 ≤ 60)).trans
    (by linarith [add_one_le_exp (V^60)])
  apply (tmean_one _ ((log_nonneg_iff hx).mp hx')).trans
  rw [div_le_div_iff₀ hx (by positivity),one_mul]
  refine (mul_le_mul h₃ h₄ (by positivity) (by positivity)).trans ?_
  rw [← exp_add,← le_log_iff_exp_le hx]
  linarith

theorem wave_approx_room (hv : 2 ≤ V) (hx : 0 < x) (hL : 4*V^60 ≤ log x)
    (hly : V^120 ≤ log y) (ht : CofactorRoom t x y (V^60) (V^25)) :
    ‖tmean t x (fun _ => 1) - waveAverage t x‖ ≤ 1/V^24 := by
  have hv₁ : 1 ≤ V := by linarith
  have hv₀ := zero_lt_one.trans_le hv₁
  have h₁ := one_le_pow₀ hv₁ (n:=60)
  have h₂ := (one_le_pow₀ hv₁ (n:=120)).trans hly
  have hx' : 1 ≤ log x := by linarith
  rcases ht with ht | ht
  · exact wave_approx hv hx (by linarith) hly ht
  have he : 1 ≤ V^60 + 2*V^25*log y := h₁.trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (by linarith)))
  have h₃ : 3+|t| ≤ exp (V^60) :=
    (le_mul_of_one_le_right (by positivity : 0 ≤ 3+|t|) h₂).trans (le_trans
      (mul_le_mul_of_nonneg_right (add_le_add_right
        (le_mul_of_one_le_right (abs_nonneg t) he) _) (by linarith)) ht)
  have h₄ : V^24 ≤ exp (V^60) := (pow_le_pow_right₀ hv₁ (by decide : 24 ≤ 60)).trans
    (by linarith [add_one_le_exp (V^60)])
  have h₅ : log x ≤ exp (log x/2) := by
    have hh := pow_le_pow_left₀ (by linarith : 0 ≤ log x/4+1) (add_one_le_exp _) 2
    rw [sq (exp _),← exp_add,show log x/4+log x/4 = log x/2 by ring] at hh
    nlinarith [sq_nonneg (log x/4-1)]
  apply (tmean_one _ ((log_nonneg_iff hx).mp (by linarith))).trans
  rw [div_le_div_iff₀ hx (by positivity),one_mul]
  have h : 3+|t| *  log x ≤ exp (V^60)*exp (log x/2) :=
    (show 3+|t| * log x ≤ (3+|t|)*log x by linarith).trans
    (mul_le_mul h₃ h₅ (by linarith) (exp_pos _).le)
  refine (mul_le_mul h h₄ (by positivity) (by positivity)).trans ?_
  rw [← exp_add,← exp_add,← le_log_iff_exp_le hx]
  linarith

theorem center_drift_room (hv : 2 ≤ V) (hX : 0 < X) (hL : V^120 ≤ log X)
    (hy : 1 ≤ y) (hly : V^120 ≤ log y) (hx : 0 < x)
    (he : |log x-log X| ≤ V^60) (ht : CofactorRoom t x y (V^60) (V^25))
    (hf : Phase f) (hm : MassBound f V) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) (hc : Convolves (diffCoeff f) (observe y B) g) :
    ‖tmean t x (center X g)‖ ≤ 85000/V^24 := by
  have hv₀ : 0 < V := by linarith
  have ha := middle_drift_room hv hX hL hy hly hx he ht hf hm hB hc
  have hb := wave_approx_room hv hx (by linarith [log_margin hv hL,(abs_le.mp he).1,pow_nonneg hv₀.le 60]) hly ht
  rw [mean_center,mul_comm (tmean 0 X g)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (waveAverage t x * tmean 0 X g) _).trans ?_
  rw [← sub_mul,norm_mul,norm_sub_rev (waveAverage t x)]
  have he' := (mul_le_of_le_one_right (norm_nonneg _) (tmean_bound 0 hX hg)).trans hb
  refine (add_le_add ha he').trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem center_drift (hv : 2 ≤ V) (hX : 0 < X) (hL : V^120 ≤ log X)
    (hy : 1 ≤ y) (hly : V^120 ≤ log y) (hx : 0 < x)
    (he : |log x-log X| ≤ V^60) (ht : (3+|t| * log x)*log y ≤ exp (V^60))
    (hf : Phase f) (hm : MassBound f V) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) (hc : Convolves (diffCoeff f) (observe y B) g) :
    ‖tmean t x (center X g)‖ ≤ 85000/V^24 :=
  center_drift_room hv hX hL hy hly hx he (Or.inl ht) hf hm hB hg hc

end
end AffineElliott
end
