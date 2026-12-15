module

public import AffineElliott.DiffTail
public import AffineElliott.CofactorDrift

/-! # Transferring cofactor stability through the middle primes -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {x X y V t : ℝ} {B f g : ℕ → ℂ}

/-- Cut at a common location so both inner means have the required length. -/
def coreDivisors (X V : ℝ) : Finset ℕ := Ioc 0 ⌊exp (log X-6*V^60)⌋₊

theorem mem_core {d : ℕ} :
    d ∈ coreDivisors X V ↔ 0 < d ∧ log d ≤ log X - 6*V^60 := by
  rw [coreDivisors,mem_Ioc]
  exact and_congr_right fun hd => by rw [log_floor_iff hd (exp_pos _),log_exp]

theorem core_sub (hx : 0 < x) (he : |log x - log X| ≤ V^60) :
    coreDivisors X V ⊆ Ioc 0 ⌊x⌋₊ := by
  intro d hd
  obtain ⟨a,b⟩ := mem_core.mp hd
  have h₁ : 0 ≤ V^60 := by positivity
  exact mem_Ioc.mpr ⟨a,(log_floor_iff a hx).mpr (by linarith [(abs_le.mp he).1])⟩

theorem log_margin (hv : 2 ≤ V) (hX : V^120 ≤ log X) :
    12*V^60 ≤ log X := by
  have he : 12 ≤ V^60 := le_trans (by norm_num : (12:ℝ) ≤ 2^60)
    (pow_le_pow_left₀ (by norm_num) hv 60)
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ V^60)).trans
    ((by ring : V^60*V^60 = V^120).le.trans hX)

theorem core_restrict (t : ℝ) (hv : 2 ≤ V) (hX : V^120 ≤ log X)
    (hx : 0 < x) (he : |log x-log X| ≤ V^60) (hf : Phase f) (hm : MassBound f V)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) :
    ‖(∑ d ∈ Ioc 0 ⌊x⌋₊, outerTerm (diffCoeff f) g t x d) -
      ∑ d ∈ coreDivisors X V, outerTerm (diffCoeff f) g t x d‖ ≤ 512/V^24 := by
  have hv₁ : 1 ≤ V := by linarith
  have hv₀ := zero_lt_one.trans_le hv₁
  have h₁ := log_margin hv hX
  have h₂ := one_le_pow₀ hv₁ (n:=60)
  have h₃ : 0 < log X := by linarith
  have h₄ : 1 ≤ x := (log_nonneg_iff hx).mp (by linarith [(abs_le.mp he).1])
  have hN := Nat.floor_pos.mpr h₄
  have hl := log_le_log (Nat.cast_pos.mpr hN) (Nat.floor_le hx.le)
  apply (sum_restrict (core_sub hx he)).trans
  refine (sum_le_sum (fun d hd => outer_bound t hx
    (mem_Ioc.mp (mem_sdiff.mp hd).1).1 hg)).trans ?_
  refine (diff_band hf hm hv₀.le h₃ (show 0 ≤ 7*V^60 by positivity) hN ?_).trans ?_
  · intro d hd
    obtain ⟨a,b⟩ := mem_sdiff.mp hd
    have hk := lt_of_not_ge fun k => b (mem_core.mpr ⟨(mem_Ioc.mp a).1,k⟩)
    exact ⟨a,by linarith,by linarith [(abs_le.mp he).2]⟩
  rw [le_div_iff₀ (by positivity : 0 < V^24)]
  calc
    _ ≤ 2 * (32*V/log X) * (8*V^60) * V^24 := by gcongr; linarith
    _ = 512 * V^85 / log X := by ring
    _ ≤ _ := (div_le_iff₀ h₃).mpr (mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hv₁ (by decide : 85 ≤ 120)).trans hX) (by norm_num))

theorem middle_drift_room (hv : 2 ≤ V) (hX : 0 < X) (hL : V^120 ≤ log X)
    (hy : 1 ≤ y) (hly : V^120 ≤ log y) (hx : 0 < x)
    (he : |log x-log X| ≤ V^60) (ht : CofactorRoom t x y (V^60) (V^25))
    (hf : Phase f) (hm : MassBound f V) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (hc : Convolves (diffCoeff f) (observe y B) g) :
    ‖tmean t x g - waveAverage t x * tmean 0 X g‖ ≤ 84000/V^24 := by
  have hv₀ : 0 < V := by linarith
  have h₀' : 0 ≤ V^60 := by positivity
  have hog (n : ℕ) (hn : 0 < n) : ‖observe y B n‖ ≤ 1 := hB _ (parts_pos y hn).2
  have ha := core_restrict t hv hL hx he hf hm hog
  have hb := core_restrict 0 hv hL hX (by simp; positivity) hf hm hog
  have h₁ : ∀ d ∈ coreDivisors X V, 0 < d ∧
      ‖tmean t (x/d) (observe y B) - waveAverage t (x/d) * tmean 0 (X/d) (observe y B)‖ ≤
        82000/V^25 := by
    intro d hd
    obtain ⟨hd,hl⟩ := mem_core.mp hd
    have h₀ : (0:ℝ) < d := by positivity
    refine ⟨hd,cofactor_rate_room hv hy hly (by positivity) (by positivity) ?_ ?_ ?_ ?_ hB⟩
    · rw [log_div hx.ne' h₀.ne']; linarith [(abs_le.mp he).1]
    · rw [log_div hX.ne' h₀.ne']; linarith
    · rwa [log_div hx.ne' h₀.ne',log_div hX.ne' h₀.ne',sub_sub_sub_cancel_right]
    · exact ht.shrink hy (by positivity) (div_le_self hx.le (by exact_mod_cast hd))
  have hh := compare_main (g:=diffCoeff f) hx h₁
  have h₂ : (∑ d ∈ coreDivisors X V, ‖diffCoeff f d‖/d) ≤ V := hm _
  have hw := hh.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
  rw [tmean_convolution t hx hc,tmean_convolution 0 hX hc]
  refine (compare_three (wave_average_bound _ hx) ha hw hb).trans ?_
  rw [show V*(82000/V^25) = 82000/V^24 by field_simp,← add_div,← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem middle_drift (hv : 2 ≤ V) (hX : 0 < X) (hL : V^120 ≤ log X)
    (hy : 1 ≤ y) (hly : V^120 ≤ log y) (hx : 0 < x)
    (he : |log x-log X| ≤ V^60) (ht : (3+|t| * log x)*log y ≤ exp (V^60))
    (hf : Phase f) (hm : MassBound f V) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (hc : Convolves (diffCoeff f) (observe y B) g) :
    ‖tmean t x g - waveAverage t x * tmean 0 X g‖ ≤ 84000/V^24 :=
  middle_drift_room hv hX hL hy hly hx he (Or.inl ht) hf hm hB hc

end
end AffineElliott
end
