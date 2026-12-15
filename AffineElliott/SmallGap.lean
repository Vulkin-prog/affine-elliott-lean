module

public import AffineElliott.WideSeparation
public import AffineElliott.PhaseFactor
public import AffineElliott.LocalLoss

/-! # Separation at an arbitrary fixed Archimedean gap -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH

theorem arch_nat_mul (u : ℝ) (p m : ℕ) : arch (m*u) p = arch u p ^ m := by
  induction m with
  | zero => simp [arch]
  | succ m ih => rw [Nat.cast_succ,add_mul,one_mul,arch_add,ih,pow_succ]

theorem twist_nat_mul {q m : ℕ} (χ : DirichletCharacter ℂ q) (s : ℝ)
    {p : ℕ} (hp : 0 < p) (hm : 0 < m) :
    twist (χ^m) (m*s) p = twist χ s p ^ m := by
  have e : (χ^m) p = χ p ^ m := by
    induction m,hm using Nat.le_induction with
    | base => simp
    | succ m _ ih => rw [pow_succ,MulChar.mul_apply,ih,pow_succ]
  rw [twist,twist,e,← arch_eq hp,← arch_eq hp,arch_nat_mul,mul_pow]

theorem unit_power_cost {z : ℂ} (hz : ‖z‖ = 1 ∨ z = 0) {m : ℕ} (hm : 0 < m) :
    1 - (z^m).re ≤ (m:ℝ)^2 * (1-z.re) := by
  rcases hz with h|rfl
  · have e := pow_le_pow_left₀ (norm_nonneg _) (pow_loss h.le m) 2
    rw [mul_pow,unit_diff h,unit_diff (show ‖z^m‖ = 1 by rw [norm_pow,h,one_pow])] at e
    linarith
  simp only [zero_pow hm.ne',Complex.zero_re,sub_zero,mul_one]
  exact one_le_pow₀ (by exact_mod_cast hm)

theorem amplify_distance {q m : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (u s X : ℝ) (hm : 0 < m) :
    distSq (arch (m*u)) (twist (χ^m) (m*s)) X ≤
      (m:ℝ)^2 * distSq (arch u) (twist χ s) X := by
  rw [distSq,distSq,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hp' := (mem_filter.mp hp).2.pos
  rw [arch_nat_mul,twist_nat_mul χ s hp' hm,map_pow,← mul_pow,← mul_div_assoc]
  refine div_le_div_of_nonneg_right (unit_power_cost ?_ hm) (Nat.cast_nonneg _)
  rw [twist,← arch_eq hp']
  by_cases h : p.Coprime q
  · left
    rw [norm_mul,RCLike.norm_conj,norm_mul,char_unit χ h,(arch_phase u).2 _ hp',
      (arch_phase s).2 _ hp',mul_one,mul_one]
  right
  rw [char_nonunit _ h,zero_mul,map_zero,mul_zero]

theorem self_distance (u X : ℝ) :
    distSq (arch u) (twist (1 : DirichletCharacter ℂ 1) u) X = 0 := by
  refine sum_eq_zero fun p hp => ?_
  have hp' := (mem_filter.mp hp).2.pos
  rw [twist,← arch_eq hp',MulChar.one_apply ((ZMod.isUnit_iff_coprime p 1).mpr (by simp)),
    one_mul,(arch_phase u).cancel hp',Complex.one_re,sub_self,zero_div]

/-- Amplification makes the separation uniform at every fixed positive gap,
even for moduli up to any fixed power of the observation scale. -/
theorem fixed_gap (hGRH : DirichletLNonvanishingRightOfHalf)
    {ρ : ℝ} (hρ : 0 < ρ) (D : ℕ) (B : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X^D →
      ∀ (χ : DirichletCharacter ℂ q) (u s : ℝ), |u| ≤ X^D → |s| ≤ X^D →
        ρ ≤ |u-s| → B < distSq (arch u) (twist χ s) X := by
  obtain ⟨m,hm⟩ := exists_nat_gt (400/ρ)
  have hm' := (div_lt_iff₀ hρ).mp hm
  have hmp : 0 < m := by exact_mod_cast (div_pos (by norm_num : (0:ℝ) < 400) hρ).trans hm
  filter_upwards [polynomial_separation hGRH (A:=↑(D+1:ℕ)) (by simp) zero_lt_one,
    eventually_ge_atTop 1,eventually_ge_atTop (m:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (16*m^2*B)]
    with X hx hx₁ hxm hb
  rw [rpow_natCast] at hx
  have hX : 0 < X := by linarith
  have step : X^D ≤ X^(D+1) := pow_le_pow_right₀ hx₁ (by omega)
  have mulbound (t : ℝ) (h : |t| ≤ X^D) : |m*t| ≤ X^(D+1) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),pow_succ']
    gcongr
  intro q _ hq χ u s hu hs hgap
  by_contra! hsmall
  have hf := (arch_phase (m*u)).1
  have h := (hx X (by rw [rpow_one,exp_log hX]) le_rfl _ _ hf hf (fun _ _ => rfl) 1 q
    (by rw [Nat.cast_one]; exact one_le_pow₀ hx₁) (hq.trans step) 1 (χ^m)
    _ _ (mulbound u hu) (mulbound s hs) (by
      rw [self_distance,zero_add]
      refine (amplify_distance χ u s X hmp).trans
        ((mul_le_mul_of_nonneg_left hsmall (sq_nonneg (m:ℝ))).trans ?_)
      change 16*(m:ℝ)^2*B ≤ log (log X) at hb
      linarith)).2
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h
  exact (hm'.trans_le (mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg m))).not_ge h.le

end
end AffineElliott
end
