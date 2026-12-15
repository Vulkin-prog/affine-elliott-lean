module

public import AffineElliott.LargeLabels
public import AffineElliott.EmpiricalTV
public import AffineElliott.WindowIntegral

/-! # Near maximal total variation for adjacent rough parts -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {I : Finset ℕ} {X y : ℝ} {n m : ℕ}

theorem label_identifies (hx : 1 < X) (hi : InScale X I)
    (hn : n ∈ retainedLabels X y I) (hm : m ∈ I) (he : labelPair y n = labelPair y m) :
    n = m := by
  obtain ⟨hn,hl,hr⟩ := mem_filter.mp hn
  obtain ⟨hn₁,hn₂⟩ := hi.2 n hn
  obtain ⟨hm₁,hm₂⟩ := hi.2 m hm
  have hx₀ := zero_lt_one.trans hx
  have hn' := Nat.cast_pos.mp (hx₀.trans_le hn₁)
  have hm' := Nat.cast_pos.mp (hx₀.trans_le hm₁)
  have h₁ := rough_dvd y hn'
  have h₂ := rough_dvd y (Nat.succ_pos n)
  have h₃ : rough y n ∣ m := (show rough y n = rough y m from congrArg Prod.fst he).symm ▸
    rough_dvd y hm'
  have h₄ : rough y (n+1) ∣ m+1 := (show rough y (n+1) = rough y (m+1) from
    congrArg Prod.snd he).symm ▸ rough_dvd y (Nat.succ_pos m)
  have hc := ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)).of_dvd_left h₁).of_dvd_right h₂
  have hh : X < ((rough y n * rough y (n+1) : ℕ):ℝ) := by
    have h := one_le_rpow hx.le (by norm_num : (0:ℝ) ≤ 4/5)
    rw [Nat.cast_mul]
    have hd : 0 < labelCut X := rpow_pos_of_pos hx₀ _
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right hl (hd.trans hr))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hr.le hd.le)
    rw [← sq,label_size hx₀]
    exact le_mul_of_one_le_right hx₀.le h
  rcases lt_trichotomy n m with h|h|h
  · have e : rough y (n+1) ∣ m-n := by simpa using Nat.dvd_sub h₄ h₂
    have hdiv := hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub h₃ h₁) e
    have hb := hh.trans_le (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.sub_pos_of_lt h) hdiv))
    rw [Nat.cast_sub h.le] at hb
    linarith
  · exact h
  have e : rough y (n+1) ∣ n-m := by simpa using Nat.dvd_sub h₂ h₄
  have hdiv := hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub h₁ h₃) e
  have hb := hh.trans_le (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.sub_pos_of_lt h) hdiv))
  rw [Nat.cast_sub h.le] at hb
  linarith

def labelTV (I : Finset ℕ) (y : ℝ) := empiricalTV I (rough y) (fun n => rough y (n+1))

theorem labelTV_bound (hx : 4 ≤ X) (hi : IntervalPoints X (2*X) I) (hy : 1 ≤ y) :
    1 - 480*(log y / log X) - 18 / X^((4:ℝ)/5) ≤ labelTV I y := by
  have hx₀ : 0 < X := by linarith
  have hx₁ : 1 < X := by linarith
  have h := hi.inScale (X:=X) le_rfl le_rfl
  have hc : X ≤ 2*(I.card:ℝ) := by
    have hh := count_endpoints hx₀.le le_rfl le_rfl (by linarith) hi
    linarith [(abs_le.mp hh).1]
  have hi' : 0 < (I.card:ℝ) := by linarith
  have he := empiricalTV_lower (f:=rough y) (g:=fun n => rough y (n+1))
    (S:=retainedLabels X y I) (D:=3*X/labelCut X) (card_pos.mp (Nat.cast_pos.mp hi'))
    (filter_subset _ _) (fun n hn => label_fibre (y:=y) hx₁.le h (a:=0) (by decide)
      (mem_filter.mp hn).2.1) (fun n hn => label_fibre (y:=y) hx₁.le h le_rfl
      (mem_filter.mp hn).2.2)
  apply le_trans _ he
  apply sub_le_sub
  · rw [le_div_iff₀ hi']
    have hu := lost_labels hx₁ h hy
    have hl := log_pos hx₁
    rw [mul_div_assoc] at hu
    linarith only [hu,mul_le_mul_of_nonneg_right hc (div_nonneg (log_nonneg hy) hl.le)]
  rw [div_pow,label_size hx₀]
  have ht : 0 < X^((4:ℝ)/5) := by positivity
  field_simp
  linarith

/-- This includes every choice log y = o(log X). -/
theorem variation_limit {I : ℝ → Finset ℕ} {y : ℝ → ℝ}
    (hi : ∀ᶠ X in atTop, IntervalPoints X (2*X) (I X))
    (hy : ∀ᶠ X in atTop, 1 ≤ y X)
    (hs : Tendsto (fun X => log (y X)/log X) atTop (𝓝 0)) :
    Tendsto (fun X => labelTV (I X) (y X)) atTop (𝓝 1) := by
  have ht : Tendsto (fun X : ℝ => 18 / X^((4:ℝ)/5)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
  have hl : Tendsto (fun X => 1 - 480*(log (y X)/log X) - 18/X^((4:ℝ)/5)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub (hs.const_mul 480)).sub ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 4,hi,hy] with X hX hI hY using labelTV_bound hX hI hY
  exact Eventually.of_forall fun _ => empiricalTV_le _ _ _

theorem maximal_variation {I : ℝ → Finset ℕ}
    (hi : ∀ᶠ X in atTop, IntervalPoints X (2*X) (I X)) :
    Tendsto (fun X => labelTV (I X) (exp √(log X))) atTop (𝓝 1) := by
  apply variation_limit hi (Eventually.of_forall fun _ => one_le_exp_iff.mpr (sqrt_nonneg _))
  have h : Tendsto (fun X => 1/√(log X)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_log_atTop)
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with X hx
  have hl := log_pos hx
  rw [log_exp,div_eq_div_iff (sqrt_pos_of_pos hl).ne' hl.ne',one_mul,← sq,sq_sqrt hl.le]

end
end AffineElliott
end
