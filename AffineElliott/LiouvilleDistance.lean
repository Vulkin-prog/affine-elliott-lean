module

public import AffineElliott.LiouvilleSum

/-! # The sharp logarithmic lower bound for Liouville in polynomial boxes -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {q : ℕ} {D P A X η t y α δ : ℝ}

theorem sign_telescope (hη : 0 < η) (he : η ≤ 1) (hp : 0 < P) (hl : 1 ≤ log P)
    (hy : P ≤ y) (χ : DirichletCharacter ℂ q) (t : ℝ)
    (h : ∀ D : ℝ, P ≤ D → D ≤ y →
      signPotential η (principalFlag χ) t ((1+η)*D) - signPotential η (principalFlag χ) t D ≤
        (1+η) * ∑ p ∈ Ico ⌈D⌉₊ ⌈(1+η)*D⌉₊ with p.Prime, charge liou (twist χ t) p) :
    signPotential η (principalFlag χ) t y - signPotential η (principalFlag χ) t P ≤
      5 + (1+η) * ∑ p ∈ highPrimes P y, charge liou (twist χ t) p := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (y/P) (by linarith : 1 < 1+η)
  have hx := (div_lt_iff₀ hp).mp hn
  clear hn
  have hy' := (hp.trans_le hy).le
  induction n generalizing P with
  | zero => simp only [pow_zero,one_mul] at hx; exact (hx.not_ge hy).elim
  | succ n ih =>
    rcases lt_or_ge y ((1+η)*P) with hb|hb
    · have h₁ := sign_short (flag_range χ).1 (flag_range χ).2 t hη hp hl hy
        (hb.trans_le (by nlinarith))
      exact h₁.trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
        (sum_nonneg fun p hg => charge_nonneg liou_phase.1 (twist_disk χ t) ((high_mem hy').mp hg).1)))
    have ha : P ≤ (1+η)*P := by nlinarith
    rw [pow_succ,mul_assoc] at hx
    have hh := ih (P:=(1+η)*P) (by positivity) (hl.trans (log_le_log hp ha)) hb
      (fun _ hd => h _ (ha.trans hd)) hx
    rw [split_geometric hb hy' ha]
    linarith only [h P le_rfl hy,hh]

theorem sign_high (hGRH : DirichletLNonvanishingRightOfHalf) (hA : 0 ≤ A)
    (hη : 0 < η) (he : η ≤ 1) :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, 1 < y → y ≤ X →
    ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X^A → ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
      |t| ≤ X^A →
      (1-η) * (log (log y) - log (log ((log X)^10))) ≤
        9 + (1+η) * distSq liou (twist χ t) y := by
  have hg : Tendsto (fun x => (log x)^10) atTop atTop :=
    (tendsto_pow_atTop (by decide : 10 ≠ 0)).comp tendsto_log_atTop
  filter_upwards [sign_step hGRH hA hη he,hg.eventually_gt_atTop 0,
    (tendsto_log_atTop.comp hg).eventually_ge_atTop 1] with X h hp hl
  intro y hy hu q hq hq' χ t ht
  let P := (log X)^10
  have hl₁ : 0 < log P := zero_lt_one.trans_le hl
  have hy' := log_pos hy
  have hs (p : ℕ) (hp : p ∈ primes y) := charge_nonneg liou_phase.1 (twist_disk χ t) (mem_filter.mp hp).2
  change (1-η) * (log (log y) - log (log P)) ≤ 9 + (1+η) * ∑ p ∈ primes y, charge liou (twist χ t) p
  rcases le_total y P with hh|hh
  · have hy₀ := zero_lt_one.trans hy
    have h₁ := log_le_log hy' (log_le_log hy₀ hh)
    exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr h₁)).trans
      (add_nonneg (by norm_num) (mul_nonneg (by positivity) (sum_nonneg hs)))
  have h₁ := sign_telescope hη he hp hl hh χ t
    (fun D hd hu' => h D hd (hu'.trans hu) q hq' χ t ht)
  have h₂ : ∑ p ∈ highPrimes P y, charge liou (twist χ t) p ≤
      ∑ p ∈ primes y, charge liou (twist χ t) p :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p h _ => hs p h
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  obtain ⟨hc,hc'⟩ := flag_range χ
  have hd := cosMinor_range (mul_nonneg (abs_nonneg t) hl₁.le)
  have hb := cosMinor_range (mul_nonneg (abs_nonneg t) hy'.le)
  unfold signPotential at h₁
  linarith only [h₁,mul_le_mul hc' hd.2 hd.1 zero_le_one,mul_nonneg hc hb.1]

/-- Equation (liou) with an enlarged modulus range. For any positive
loss δ this bound is uniform in all the remaining parameters. -/
theorem liouville_distance (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 0 ≤ A) (hα : 0 < α) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, exp ((log X)^α) ≤ y → y ≤ X →
    ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X^A → ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
      |t| ≤ X^A → (α-δ)*log (log X) ≤ distSq liou (twist χ t) y := by
  let η := min 1 (δ/(4*α))
  have hη : 0 < η := by unfold η; positivity
  have he : η ≤ 1 := min_le_left _ _
  have h₁ := (le_div_iff₀ (by positivity : 0 < 4*α)).mp (min_le_right 1 (δ/(4*α)))
  have hm : (1+η)*(α-δ) + δ/2 ≤ (1-η)*α := by
    change η*(4*α) ≤ δ at h₁
    nlinarith
  filter_upwards [sign_high hGRH hA hη he,
    loglog_grows.eventually (loglog_little (half_pos hδ) (log 10 + 9)),
    loglog_grows.eventually_ge_atTop 1,tendsto_log_atTop.eventually_gt_atTop 1]
    with X hs he' hR hl y hy hu q hq hq' χ t ht
  have hp := zero_lt_one.trans hl
  have hL := rpow_pos_of_pos hp α
  have h₂ := hs y ((one_lt_exp_iff.mpr hL).trans_le hy) hu q hq' χ t ht
  have h₃ := log_le_log (exp_pos _) hy
  rw [log_exp] at h₃
  have h₄ := log_le_log hL h₃
  rw [log_rpow hp] at h₄
  have h₅ : 0 < log (log X) := log_pos hl
  rw [log_pow,Nat.cast_ofNat,log_mul (by norm_num : (10:ℝ) ≠ 0) h₅.ne'] at h₂
  have h₆ := add_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 10)) (log_nonneg hR)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+η)
  linarith only [h₂,he',mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr he),
    mul_le_mul_of_nonneg_right hm h₅.le,mul_nonneg hη.le h₆]

end
end AffineElliott
end
