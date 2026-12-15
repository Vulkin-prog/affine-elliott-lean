module

public import AffineElliott.WaveMarginal
public import AffineElliott.ReturnProduct
public import AffineElliott.WindowIntegral

/-! # The product of opposite rough-part phases at consecutive integers -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory intervalIntegral

variable {N : ℕ} {t X x y A δ : ℝ}

def stepSlope (_ : Fin 2) : ℕ := 1
def stepShift (j : Fin 2) := (j.val:ℤ)
def opposite (t : ℝ) (j : Fin 2) := if j = 0 then t else -t

theorem step_forms : Forms stepSlope stepShift := by
  refine ⟨by decide,fun _ => one_pos,?_⟩
  intro i j h
  simp only [beta,stepShift,stepSlope,Nat.cast_one,div_one,Int.cast_natCast] at h
  exact Fin.ext (Nat.cast_injective (R:=ℝ) h)

theorem opposite_abs (t : ℝ) (j : Fin 2) : |opposite t j| = |t| := by
  unfold opposite
  split <;> simp

theorem opposite_returns
    (h : ∀ p ∈ primes (returnCut X), ‖arch t p - 1‖ ≤ returnError X) :
    Returns X (opposite t) := by
  intro p hp j
  unfold opposite
  split
  · exact h p hp
  rw [arch_neg,show conj (arch t p) - 1 = conj (arch t p-1) by simp,Complex.norm_conj]
  exact h _ hp

theorem step_phase_bound (hx : 0 < x) (t : ℝ) :
    |logPhase stepSlope stepShift (opposite t) x| ≤ |t| / x := by
  have he : logPhase stepSlope stepShift (opposite t) x = -t * (log (x+1)-log x) := by
    simp [logPhase,Fin.sum_univ_two,stepSlope,stepShift,opposite]
    ring
  rw [he,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr (log_le_log hx (by linarith))),
    ← mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← log_div (by positivity) hx.ne']
  exact (log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)

theorem cell_near {φ : ℝ → ℝ} (hφ : Measurable φ) {n : ℕ}
    (h : ∀ x ∈ Set.uIoc (n:ℝ) (n+1), |φ x| ≤ δ) :
    ‖(∫ x in (n:ℝ)..(n+1:ℝ), wave φ x) - 1‖ ≤ δ := by
  have he : (∫ _ in (n:ℝ)..(n+1:ℝ), (1:ℂ)) = 1 := by simp
  conv_lhs => rhs; rhs; rw [← he]
  rw [← integral_sub (wave_integrable hφ _ _) intervalIntegrable_const]
  have hh : ∀ x ∈ Set.uIoc (n:ℝ) (n+1), ‖wave φ x - 1‖ ≤ δ := by
    intro x hx
    rw [wave,mul_comm]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by simpa using h x hx)
  exact (norm_integral_le_of_norm_le_const hh).trans_eq (by simp)

theorem step_integral (hN : 0 < N) (t : ℝ) :
    ‖cellIntegral (logPhase stepSlope stepShift (opposite t)) (Ico N (N+N)) - N‖ ≤ |t| := by
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr hN
  have he : (N:ℂ) = ∑ _ ∈ Ico N (N+N), (1:ℂ) := by simp
  rw [cellIntegral,he,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ (|t|/N) ?_).trans_eq
  · simp [nsmul_eq_mul,mul_div_cancel₀ _ hn.ne']
  intro n h
  apply cell_near (by unfold logPhase; fun_prop)
  intro x hx
  rw [Set.uIoc_of_le (by simp)] at hx
  have hl := (Nat.cast_le (α:=ℝ) |>.mpr (mem_Ico.mp h).1).trans hx.1.le
  exact (step_phase_bound (hn.trans_le hl) t).trans (div_le_div_of_nonneg_left (abs_nonneg _) hn hl)

/-- This is precisely the observation average at n,n+1 on [N,2N). -/
def neighborMean (N : ℕ) (y t : ℝ) :=
  (∑ n ∈ Ico N (N+N), roughWave y t n * roughWave y (-t) (n+1)) / (N:ℂ)

theorem neighbor_joint (N : ℕ) (y t : ℝ) :
    neighborMean N y t = joint stepSlope stepShift
      (fun i => roughWave y (opposite t i)) (fun _ => 1) (Ico N (N+N)) / (N:ℂ) := by
  have h (n : ℕ) : ((n:ℤ)+1).toNat = n+1 := by omega
  simp [neighborMean,joint,Fin.prod_univ_two,stepSlope,stepShift,opposite,lin,h]

theorem neighbor_formula (hA : 0 < A) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ y : ℝ, 0 ≤ y → y ≤ (log N)^A →
      ∀ t : ℝ, |t| ≤ (N:ℝ)^((1:ℝ)/2) →
      ‖neighborMean N y t - waveProduct stepSlope stepShift y (opposite t)‖ ≤ δ := by
  have hl := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (rough_wave_formula step_forms (A:=1) le_rfl (half_pos hδ)),
    tendsto_natCast_atTop_atTop.eventually (polylog_below hA),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (1:ℝ),hl.eventually_ge_atTop (2/δ)]
    with N h h' hx hl y hy hu t ht
  have hn := zero_lt_one.trans hx
  change 2/δ ≤ (N:ℝ)^((1:ℝ)/2) at hl
  have ht' : |t| ≤ δ/2*N := by
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hl)
      (rpow_pos_of_pos hn ((1:ℝ)/2)).le
    rw [mul_right_comm _ δ,← rpow_add hn,show (1:ℝ)/2+1/2=1 by norm_num,rpow_one] at hh
    linarith
  have he := h y hy (hu.trans (h' _ hx (le_self_pow₀ hx.le (by decide))))
    (opposite t) (fun j => by
      rw [opposite_abs]
      exact ht.trans (rpow_le_rpow_of_exponent_le hx.le (by norm_num))) _ (natural_scale N)
  rw [neighbor_joint,div_sub' (by exact_mod_cast hn.ne' : (N:ℂ) ≠ 0),norm_div,
    Complex.norm_natCast,div_le_iff₀ hn,mul_comm (N:ℂ)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add he ?_).trans
    (show δ/2*N + δ/2*N ≤ δ*N by linarith))
  rw [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (waveProduct_bound step_forms _ _)).trans
    ((step_integral (Nat.cast_pos.mp hn) t).trans ht')

end
end AffineElliott
end
