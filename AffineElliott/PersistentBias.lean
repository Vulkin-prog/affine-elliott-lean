module

public import AffineElliott.BiasScales

/-! # A one-twist criterion from a prime bias of square root size -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH

/-- A uniform lower bound on the complex prime correlation at every
sufficiently large cutoff. No direction for that correlation is prescribed. -/
def PersistentBias (f h : ℕ → ℂ) :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℝ in atTop, η * √(log (log X)) ≤ ‖Bias.value f h X‖

variable {f : ℕ → ℂ} {q : ℕ} {χ : DirichletCharacter ℂ q} {s : ℝ}

theorem PersistentBias.convergence (hb : PersistentBias f (twist χ s))
    (hGRH : DirichletLNonvanishingRightOfHalf) (hf : MultiplicativeDisk f)
    (hq : 0 < q) (hχ : χ.IsPrimitive) : ConvergesToTwist f χ s := by
  intro ρ hρ K D
  let _ : NeZero q := ⟨hq.ne'⟩
  obtain ⟨η,hη,hbig⟩ := hb
  let H := max K 1
  have hH : 0 < H := zero_lt_one.trans_le (le_max_right ..)
  have hc : 0 < η^2/64 := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (H/(η^2/64))
  obtain ⟨ε,hε,he⟩ := Bias.repeated_loss hf (twist_disk χ s).disk hη hH hbig n
  filter_upwards [he,Bias.off_twist hGRH (by positivity : (0:ℝ) ≤ ↑(D+2:ℕ)) hρ hε,
    eventually_ge_atTop 2,eventually_ge_atTop (q:ℝ),eventually_ge_atTop |s|,
    eventually_ge_atTop K] with X hmany hw hx hq' hs hk
  rw [rpow_natCast] at hw
  intro t ht hclose
  obtain ⟨b,hb,hb',ψ,hψ,hd⟩ := hclose
  let _ : NeZero b := ⟨hb.ne'⟩
  have hlt : 1 ≤ X := by linarith
  have hl : X ≤ X^(D+1) := le_self_pow₀ hlt (by omega)
  have hr : X^D ≤ X^(D+1) := pow_le_pow_right₀ hlt (by omega)
  have hprod : ((b*q:ℕ):ℝ) ≤ X^(D+2) := by
    rw [Nat.cast_mul,pow_succ]
    exact mul_le_mul (hb'.trans (hk.trans hl)) hq' (by positivity) (by positivity)
  have hdiff : |t-s| ≤ X^(D+2) := by
    rw [pow_succ]
    nlinarith [abs_sub t s,ht.trans hr,hs.trans hl, show 0 ≤ X^(D+1) by positivity]
  have hagree : quotientChar ψ χ = 1 ∧ |t-s| < ρ := by
    by_contra h
    have hbad : quotientChar ψ χ ≠ 1 ∨ ρ ≤ |t-s| :=
      or_iff_not_imp_left.mpr fun e => le_of_not_gt fun g => h ⟨not_not.mp e,g⟩
    have small := hw _ hprod (quotientChar ψ χ) (t-s) hdiff hbad
    have hu : distSq f (twist ψ t) X ≤ H := hd.trans (le_max_left ..)
    have hlower := hmany b ψ t hu (fun Y hy hy' => by
      rw [Bias.twist_value]
      exact small Y hy hy')
    exact ((div_lt_iff₀ hc).mp hn).not_ge (hlower.trans hu)
  obtain ⟨e,heq⟩ := (quotient_principal.mp hagree.1).unique hψ hχ
  subst b
  obtain rfl := eq_of_heq heq
  exact ⟨hb',hd,hagree.2⟩

/-- With a persistent bias against one primitive twist, the uniform
divergence condition in the corrected Elliott conjecture is equivalent
to divergence from that one fixed twist. -/
theorem strong_iff_of_bias (hGRH : DirichletLNonvanishingRightOfHalf)
    (hf : MultiplicativeDisk f) (hq : 0 < q) (hχ : χ.IsPrimitive)
    (hb : PersistentBias f (twist χ s)) :
    Strong f ↔ ∀ B : ℝ, ∃ Y : ℝ, B < distSq f (twist χ s) Y :=
  (hb.convergence hGRH hf hq hχ).strong_iff hf hq

/-- Every sublinear squared distance supplies a persistent bias, since
the real part of the bias is then asymptotic to log log X. -/
theorem ThinDistance.persistent {h : ℕ → ℂ} (ht : ThinDistance f h) :
    PersistentBias f h := by
  obtain ⟨C,hC⟩ := prefix_mertens
  refine ⟨1/2,by norm_num,?_⟩
  filter_upwards [ht (1/4) (by norm_num),eventually_ge_atTop 2,
    loglog_grows.eventually_ge_atTop (4*C),loglog_grows.eventually_ge_atTop 1]
    with X hd hx hc hl
  have he : (Bias.value f h X).re = (∑ p ∈ primes X, 1/(p:ℝ)) - distSq f h X := by
    rw [Bias.value,Bias.integral,Complex.re_sum,distSq,← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
    ring
  have hs : √(log (log X)) ≤ log (log X) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith,by nlinarith⟩
  apply le_trans _ (Complex.re_le_norm _)
  rw [he]
  linarith [(abs_le.mp (hC X hx)).1]

/-- Direct form with the prime sum displayed. Under a lower bound
on its modulus, one tests divergence at the specified fixed twist. -/
theorem prime_bias_criterion (hGRH : DirichletLNonvanishingRightOfHalf)
    {g : ℕ → ℂ} (hg : MultiplicativeDisk g)
    {m : ℕ} (hm : 0 < m) (ξ : DirichletCharacter ℂ m) (hξ : ξ.IsPrimitive) (u : ℝ)
    (h : ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℝ in atTop,
      η * √(log (log X)) ≤ ‖∑ p ∈ primes X, g p * conj (twist ξ u p) / p‖) :
    Strong g ↔ Tendsto (fun X : ℝ => distSq g (twist ξ u) X) atTop atTop := by
  rw [strong_iff_of_bias hGRH hg hm hξ (s:=u) h]
  constructor
  · intro hu
    apply tendsto_atTop.mpr
    intro B
    obtain ⟨Y,hY⟩ := hu B
    exact (eventually_ge_atTop Y).mono fun X hx => hY.le.trans (distance_mono hg ξ u hx)
  · intro ht B
    exact (ht.eventually_gt_atTop B).exists

end
end AffineElliott
end
