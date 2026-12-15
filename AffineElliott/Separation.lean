module

public import AffineElliott.RepelBand

/-! # Uniform separation without primitivity in the dyadic estimate -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH Chowla.PrimeTwist

variable {A γ : ℝ}

theorem loglog_little (hγ : 0 < γ) (C : ℝ) :
    ∀ᶠ r : ℝ in atTop, log r + C < γ*r := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).def
    (show 0 < γ/2 by positivity)
  filter_upwards [h,eventually_gt_atTop (2*C/γ),eventually_ge_atTop 0] with r h₁ h₂ h₃
  change ‖log r‖ ≤ γ/2 * ‖r ^ (1:ℝ)‖ at h₁
  rw [rpow_one,norm_of_nonneg h₃] at h₁
  linarith [(div_lt_iff₀ hγ).mp h₂,Real.le_norm_self (log r)]

theorem loglog_grows : Tendsto (fun x => log (log x)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_log_atTop

theorem log_power_grows (hγ : 0 < γ) : Tendsto (fun x => (log x)^γ) atTop atTop :=
  (tendsto_rpow_atTop hγ).comp tendsto_log_atTop

/-- The primes below any fixed power of log X occupy a vanishing fraction
of the harmonic mass of primes up to exp((log X)^γ). -/
theorem high_supply (hγ : 0 < γ) (hA : 0 < A) :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, exp ((log X)^γ) ≤ y →
    γ/2 * log (log X) + 3 < ∑ p ∈ highPrimes ((log X)^A) y, 1/(p:ℝ) := by
  obtain ⟨C,hC,h⟩ := high_mass
  filter_upwards [(log_power_grows hA).eventually_ge_atTop 2,
    loglog_grows.eventually (loglog_little (show 0 < γ/2 by positivity) (log A + C + 3)),
    loglog_grows.eventually_gt_atTop 0,tendsto_log_atTop.eventually_gt_atTop 0] with X hp he hr hx
  intro y hy
  have hl := log_le_log (exp_pos _) hy
  rw [log_exp] at hl
  have hl' := log_le_log (rpow_pos_of_pos hx _) hl
  rw [log_rpow hx] at hl'
  have e : log (log ((log X)^A)) = log A + log (log (log X)) := by
    rw [log_rpow hx,log_mul hA.ne' (by exact ne_of_gt hr)]
  have hP : (log X)^A ≤ y := by
    have h₁ : log (log ((log X)^A)) ≤ log (log y) := by linarith [mul_pos hγ hr]
    exact (log_le_log_iff (by linarith : 0 < (log X)^A) ((exp_pos _).trans_le hy)).mp
      ((log_le_log_iff (log_pos (by linarith)) ((rpow_pos_of_pos hx _).trans_le hl)).mp h₁)
  exact lt_of_lt_of_le (by linarith) (h _ _ hp hP)

theorem logarithm_box (hA : 1 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∀ q b : ℕ, (q:ℝ) ≤ (log X)^A → (b:ℝ) ≤ (log X)^A →
    (↑(q*b):ℝ) ≤ X^(A+A) ∧ (↑(q*b):ℝ) < (log X)^(2*A+44) := by
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 1,eventually_gt_atTop 1] with X h hx
  intro q b hq hb
  have hp : 0 < X := by linarith
  have hn : 0 ≤ log X := by linarith
  have hk : (↑(q*b):ℝ) ≤ (log X)^(A+A) := by
    rw [Nat.cast_mul,rpow_add (by linarith : 0 < log X)]
    gcongr
  exact ⟨hk.trans (rpow_le_rpow hn (log_le_self hp.le) (by linarith)),
    hk.trans_lt (rpow_lt_rpow_of_exponent_lt h (by linarith))⟩

theorem difference_box {X s t : ℝ} (hX : 2 ≤ X) (hA : 1 ≤ A)
    (hs : |s| ≤ X^A) (ht : |t| ≤ X^A) : |s-t| ≤ X^(A+A) := by
  have hx : 0 < X := by linarith
  have he : 2 ≤ X^A := hX.trans (self_le_rpow_of_one_le (by linarith) hA)
  rw [rpow_add hx]
  exact (abs_sub _ _).trans (by nlinarith)

/-- On any common prime range up to exp((log X)^γ), two good fits must agree
at the product level. Their heights differ by less than an absolute constant. -/
theorem separate_twists (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 1 ≤ A) (hγ : 0 < γ) :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, exp ((log X)^γ) ≤ y → y ≤ X →
    ∀ f g : ℕ → ℂ, CompleteDisk f → CompleteDisk g → (∀ p ∈ primes y, f p = g p) →
    ∀ (q b : ℕ) [NeZero q] [NeZero b], (q:ℝ) ≤ (log X)^A → (b:ℝ) ≤ (log X)^A →
    ∀ (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ b) (s t : ℝ),
    |s| ≤ X^A → |t| ≤ X^A →
    distSq f (twist χ s) y + distSq g (twist ψ t) y ≤ γ/16 * log (log X) →
    Aligned χ ψ ∧ |s-t| < 400 := by
  let E := 2*A+44
  have he : 44 ≤ E := by unfold E; linarith
  filter_upwards [eventually_ge_atTop 2,tendsto_log_atTop.eventually_ge_atTop 1,
    high_supply hγ (show 0 < E by linarith),logarithm_box hA,
    dyadic_small hGRH (show 0 ≤ A+A by linarith)] with X hx hl h high hdyad
  intro y hy hyX f g hf hg hag q b hq hb h₁ h₂ χ ψ s t hs ht hd
  by_contra! hbad
  have hor : quotientChar χ ψ ≠ 1 ∨ 400 ≤ |s-t| := by
    by_cases hχ : quotientChar χ ψ = 1
    · exact Or.inr (hbad (quotient_principal.mp hχ))
    exact Or.inl hχ
  obtain ⟨hm,hP⟩ := high q b h₁ h₂
  let P := (log X)^E
  have hy₀ := ((exp_pos _).trans_le hy).le
  have hc : 1 ≤ P := one_le_rpow hl (by linarith)
  have hu : (log X)^44 ≤ P := by
    rw [← rpow_natCast]
    norm_num only [Nat.cast_ofNat]
    exact rpow_le_rpow_of_exponent_le hl he
  have rep := high_repel hc hy₀ (twist_disk χ s) (twist_disk ψ t) (by
    intro D hd hD
    have hd' : D ≤ X := by linarith
    have hw := hdyad D (hu.trans hd) hd' (q*b) hm (quotientChar χ ψ) (s-t)
      (difference_box hx hA hs ht) hor
    refine le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z‖) (sum_congr rfl ?_))) hw
    intro p hp
    obtain ⟨l,_,pr⟩ := mem_dyadicPrimes.mp hp
    have e : (q*b:ℕ) < p := by exact_mod_cast (hP.trans_le (hd.trans l))
    exact (twist_quotient χ ψ s t pr.pos (Nat.coprime_of_lt_prime (NeZero.ne _) e pr)).symm)
  have hv := high_difference (P:=P) hy₀ hf hg hag χ ψ s t
  have hm' := h y hy
  change γ/2 * log (log X) + 3 < ∑ p ∈ highPrimes P y, 1/(p:ℝ) at hm'
  linarith

end
end AffineElliott
end
