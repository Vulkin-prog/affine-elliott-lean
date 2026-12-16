module

public import AffineElliott.Stretched
public import Chowla.Ladder.Last

/-! # The cost of the terminal comparison -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Ladder Chowla.Terminal ErdosGRH

variable {δ L a η : ℝ}

theorem comparison_cost (hd : 0 < δ) (hu : δ ≤ 1) (hz : z δ ≤ L) (n : ℕ) :
    exp (√(z δ)) / δ^n ≤ exp (((n:ℝ)+1)*L) := by
  have hy : 1 ≤ 1/δ := (le_div_iff₀ hd).mpr (by simpa using hu)
  have hx : 1/δ ≤ z δ := by
    simpa only [pow_one,z] using pow_le_pow_right₀ hy (by decide : 1 ≤ 100)
  have hl : -log δ ≤ L := by
    rw [← log_inv,← one_div]
    exact (log_le_self (by positivity)).trans (hx.trans hz)
  have he : √(z δ) ≤ L := by
    refine le_trans ?_ hz
    have h1 := hy.trans hx
    exact (sqrt_le_iff).mpr ⟨by linarith,by nlinarith⟩
  rw [← exp_log (pow_pos hd n),← exp_sub,log_pow,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)]

/-- The numerical loss is uniform even if the exponent used to divide
the terminal error grows as a fixed power of log log log X. -/
theorem margin (ha : 0 < a) (he : 0 < η) (d : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ p δ : ℝ, a*R x ≤ p → 0 < δ → δ ≤ 1 →
      z δ ≤ log (R x) → ∀ J : ℕ, (J:ℝ) ≤ (log (R x))^d →
      exp (√(z δ)) / δ^(2*J) / exp (p^η) ≤ exp (-(p^η)/2) := by
  have h := (isLittleO_log_rpow_rpow_atTop ((d+1:ℕ):ℝ) he).def
    (by positivity : (0:ℝ) < a^η/6)
  filter_upwards [R_tendsto.eventually h,R_tendsto.eventually_gt_atTop 0,
    (tendsto_log_atTop.comp R_tendsto).eventually_ge_atTop 1] with x hx hr hl
  intro p δ hp hd hu hz J hj
  change 1 ≤ log (R x) at hl
  change ‖log (R x) ^ ((d+1:ℕ):ℝ)‖ ≤ a^η/6 * ‖(R x)^η‖ at hx
  rw [rpow_natCast,norm_of_nonneg (by positivity : 0 ≤ log (R x) ^ (d+1)),
    norm_of_nonneg (by positivity : 0 ≤ (R x)^η)] at hx
  refine le_trans (div_le_div_of_nonneg_right (comparison_cost hd hu hz _) (exp_pos _).le) ?_
  rw [← exp_sub,exp_le_exp]
  have ht := rpow_le_rpow (by positivity : 0 ≤ a*R x) hp he.le
  rw [Real.mul_rpow ha.le hr.le] at ht
  have hy : ((↑(2*J:ℕ):ℝ)+1)*log (R x) ≤ 3*(log (R x))^(d+1) := by
    rw [pow_succ,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    push_cast
    linarith [one_le_pow₀ hl (n:=d)]
  linarith

variable {X Z : ℕ → ℝ} {σ : ℕ → Signal} {E b B C : ℝ}

/-- The weighted error made by terminal comparison is still exponentially
small after division by δ^(2J), uniformly over all the allowed lengths
and prime bands. The number of marks j and the test bounds stay fixed. -/
theorem terminal_margin (hGRH : DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s m d : ℕ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧
    ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → z δ ≤ log (R (X i)) →
      ∀ J : ℕ, (J:ℝ) ≤ (log (R (X i)))^d →
      exp (√(z δ)) / δ^(2*J) * maximal ⟨σ i,Z i,P,Q,h,S,j⟩ s m ((log P)^η)
        ≤ exp (-((log P)^η)/2) := by
  obtain ⟨t,ht,ht',he⟩ := terminal_stretched hGRH hs hn ha hb hB hC j s m
  refine ⟨t,ht,ht',?_⟩
  filter_upwards [he,hs.1.eventually (margin ha ht d),
    hs.1.eventually_gt_atTop 1] with i hi hm hx
  intro P Q h S w δ hd hu hz J hj
  have hl := log_pos hx
  have hp := log_le_log (rpow_pos_of_pos hl a) w.lowerP
  rw [log_rpow hl] at hp
  refine le_trans (mul_le_mul_of_nonneg_left (hi P Q h S w) (by positivity)) ?_
  rw [← mul_div_assoc,mul_one]
  exact hm (log P) δ hp hd hu hz J hj

/-- The terminal error after charging exp(√Z*) is o(δ^(2J)).
The actual choices Z*=δ^(-100), δ=(log log log H)^(-c/100) used
in Section 10 are allowed for the whole range H ≤ ⌈(log log X)^12⌉. -/
theorem terminal_budget (hGRH : DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s m d : ℕ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
      ∀ H : ℕ, H ≤ height (X i) → 0 < H → 0 < log (H:ℝ) → 0 < R H →
      1 ≤ triple H → ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      ∀ J : ℕ, (J:ℝ) ≤ (log (R (X i)))^d →
      let δ := threshold c H
      exp (√(z δ)) * maximal ⟨σ i,Z i,P,Q,h,S,j⟩ s m ((log P)^η)
        ≤ ε * δ^(2*J) := by
  obtain ⟨t,ht,ht',he⟩ := terminal_margin hGRH hs hn ha hb hB hC j s m d
  refine ⟨t,ht,ht',fun ε hε => ?_⟩
  have hx := ((tendsto_rpow_atTop ht).comp
    ((R_tendsto.comp hs.1).const_mul_atTop ha)).eventually_ge_atTop (-2*log ε)
  filter_upwards [he,hx,hs.1.eventually base_eventually,hs.1.eventually_gt_atTop 1,
    (R_tendsto.comp hs.1).eventually_gt_atTop 0] with i hi ht' hb' hi' hr
  intro P Q h S w H hh hH hl hr' htH c hc hc' J hj
  let δ := threshold c H
  have ht₀ : 0 < triple H := by linarith
  have hd : 0 < δ := rpow_pos_of_pos ht₀ _
  have hu : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos htH (by linarith : -(c/100) ≤ 0)
  have hz := final_log_z hc' hh hb' htH hr' hl hH
  have hw := hi P Q h S w δ hd hu hz J hj
  have hp := log_le_log (rpow_pos_of_pos (log_pos hi') a) w.lowerP
  rw [log_rpow (log_pos hi')] at hp
  change 0 < R (X i) at hr
  have hy := rpow_le_rpow (mul_pos ha hr).le hp ht.le
  have hε' : exp (-((log P)^t)/2) ≤ ε := by
    apply (le_log_iff_exp_le hε).mp
    change -2 * log ε ≤ (a*R (X i))^t at ht'
    linarith
  rw [div_mul_eq_mul_div] at hw
  exact (div_le_iff₀ (pow_pos hd (2*J))).mp (hw.trans hε')

end LastBlock

end
end AffineElliott
end
