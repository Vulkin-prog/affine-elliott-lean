module

public import AffineElliott.SmallGap
public import AffineElliott.CandidateSeparation

/-! # Positive logarithmic separation of fixed twists -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH

/-- A fixed nonzero height gap costs a positive fraction of the
logarithmic prime mass, even when both moduli grow polynomially. -/
theorem gap_fraction (hGRH : DirichletLNonvanishingRightOfHalf)
    {ρ : ℝ} (hρ : 0 < ρ) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X^D →
      ∀ (χ : DirichletCharacter ℂ q) (s : ℝ), |s| ≤ X^D →
        ρ ≤ |s| → c * log (log X) < distSq (arch 0) (twist χ s) X := by
  obtain ⟨m,hm⟩ := exists_nat_gt (400/ρ)
  have hm' := (div_lt_iff₀ hρ).mp hm
  have hmp : 0 < m := by exact_mod_cast (div_pos (by norm_num : (0:ℝ) < 400) hρ).trans hm
  refine ⟨1/16/((m:ℝ)^2),by positivity,?_⟩
  filter_upwards [polynomial_separation hGRH (A:=↑(D+1:ℕ)) (by simp) zero_lt_one,
    eventually_ge_atTop 1,eventually_ge_atTop (m:ℝ)] with X hx hx₁ hxm
  rw [rpow_natCast] at hx
  have hX : 0 < X := by linarith
  have step : X^D ≤ X^(D+1) := pow_le_pow_right₀ hx₁ (by omega)
  intro q _ hq χ s hs hgap
  have hms : |m*s| ≤ X^(D+1) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),pow_succ']
    gcongr
  by_contra! hsmall
  have hf := (arch_phase (m*0)).1
  have h := (hx X (by rw [rpow_one,exp_log hX]) le_rfl _ _ hf hf (fun _ _ => rfl) 1 q
    (by rw [Nat.cast_one]; exact one_le_pow₀ hx₁) (hq.trans step) 1 (χ^m)
    (m*0) (m*s) (by rw [mul_zero,abs_zero]; positivity) hms (by
      rw [self_distance,zero_add]
      refine (amplify_distance χ 0 s X hmp).trans
        ((mul_le_mul_of_nonneg_left hsmall (sq_nonneg (m:ℝ))).trans ?_)
      rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)])).2
  rw [mul_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h
  exact (hm'.trans_le (mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg m))).not_ge h.le

variable {q b : ℕ} {f : ℕ → ℂ}

theorem twist_distance [NeZero q] [NeZero b] (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ b) (s t X : ℝ) :
    distSq (arch 0) (twist (quotientChar χ ψ) (s-t)) X =
      distSq (twist χ s) (twist ψ t) X := by
  refine sum_congr rfl fun p hp => ?_
  rw [twist_quotient_all χ ψ s t (mem_filter.mp hp).2.pos]
  simp [arch]

/-- The ratio of the squared pretentious distance to log log X tends
to zero. The distance itself may still be unbounded. -/
def ThinDistance (f g : ℕ → ℂ) :=
  ∀ c : ℝ, 0 < c → ∀ᶠ X : ℝ in atTop, distSq f g X ≤ c * log (log X)

theorem thin_of_bounded {g : ℕ → ℂ} {B : ℝ}
    (h : ∀ X, distSq f g X ≤ B) : ThinDistance f g := by
  intro c hc
  filter_upwards [loglog_grows.eventually_ge_atTop (B/c)] with X hX
  exact (h X).trans (by rw [mul_comm]; exact (div_le_iff₀ hc).mp hX)

/-- Continuity for a fixed finite prime sum, with all parameters
except the Archimedean frequency held fixed. -/
theorem continuous_twist_distance (f : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (Y : ℝ) :
    Continuous (fun t : ℝ => distSq f (twist χ t) Y) := by
  unfold distSq
  refine continuous_finsetSum _ fun p hp => ?_
  simp only [twist,← arch_eq (mem_filter.mp hp).2.pos,arch]
  fun_prop

/-- If one fixed twist approximates the prime values in logarithmic
density, bounded fits at polynomial height can only approach that twist.
Primitivity makes the character itself unique. -/
theorem rigid_fits (hGRH : DirichletLNonvanishingRightOfHalf)
    (hf : MultiplicativeDisk f) (hq : 0 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {s : ℝ} (hthin : ThinDistance f (twist χ s))
    {ρ : ℝ} (hρ : 0 < ρ) (K : ℝ) (D : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, |t| ≤ X^D → Close f X K t →
      (q:ℝ) ≤ K ∧ distSq f (twist χ t) X ≤ K ∧ |t-s| < ρ := by
  let _ : NeZero q := ⟨hq.ne'⟩
  obtain ⟨c,hc,hgap⟩ := gap_fraction hGRH hρ (D+2)
  let u := min (c/4) (1/32)
  have hu : 0 < u := by unfold u; positivity
  filter_upwards [hgap,polynomial_separation hGRH (A:=↑(D+1:ℕ)) (by simp) zero_lt_one,
    hthin u hu,loglog_grows.eventually_ge_atTop (K/u),loglog_grows.eventually_ge_atTop 0,
    eventually_ge_atTop 2,eventually_ge_atTop |s|,eventually_ge_atTop K,
    eventually_ge_atTop (q:ℝ)] with X hg hp hd hK hL hx hs hk hq'
  intro t ht h
  obtain ⟨b,hb,hb',ψ,hψ,hψ'⟩ := h
  let _ : NeZero b := ⟨hb.ne'⟩
  have hlt : 1 ≤ X := by linarith
  have hx₀ : 0 < X := by linarith
  have hl : X ≤ X^(D+1) := le_self_pow₀ hlt (by omega)
  have hr : X^D ≤ X^(D+1) := pow_le_pow_right₀ hlt (by omega)
  have hd' := hψ'.trans (show K ≤ u * log (log X) by
    rw [mul_comm]; exact (div_le_iff₀ hu).mp hK)
  rw [rpow_natCast] at hp
  have hf' := primeExtension hf
  have ha := (hp X (by rw [rpow_one,exp_log hx₀]) le_rfl _ _ hf' hf' (fun _ _ => rfl)
    q b (hq'.trans hl) (hb'.trans (hk.trans hl)) χ ψ s t (hs.trans hl) (ht.trans hr) (by
      rw [dist_primeExtension,dist_primeExtension]
      linarith [mul_le_mul_of_nonneg_right (show u ≤ 1/32 from min_le_right ..) hL])).1
  obtain ⟨e,he⟩ := ha.unique hχ hψ
  subst b
  obtain rfl := eq_of_heq he
  refine ⟨hb',hψ',?_⟩
  by_contra! hlarge
  have hprod : ((q*q:ℕ):ℝ) ≤ X^(D+2) := by
    rw [Nat.cast_mul,pow_succ]
    exact mul_le_mul (hq'.trans hl) hq' (by positivity) (by positivity)
  have hdiff : |t-s| ≤ X^(D+2) := by
    rw [pow_succ]
    nlinarith [abs_sub t s,ht.trans hr,hs.trans hl, show 0 ≤ X^(D+1) by positivity]
  have hv := hg _ hprod (quotientChar χ χ) (t-s) hdiff hlarge
  rw [twist_distance] at hv
  have hh := disk_triangle (twist_disk χ t).disk hf' (twist_disk χ s) X
  rw [dist_primeExtension,dist_primeExtension] at hh
  linarith [mul_le_mul_of_nonneg_right (show u ≤ c/4 from min_le_left ..) hL]

/-- All polynomial-height fits with a fixed bound converge to one twist.
The bound on the conductor and the squared distance is preserved. -/
def ConvergesToTwist (f : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (s : ℝ) :=
  ∀ ρ : ℝ, 0 < ρ → ∀ K : ℝ, ∀ D : ℕ,
    ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, |t| ≤ X^D → Close f X K t →
      (q:ℝ) ≤ K ∧ distSq f (twist χ t) X ≤ K ∧ |t-s| < ρ

theorem ConvergesToTwist.bound {χ : DirichletCharacter ℂ q} {s : ℝ}
    (ha : ConvergesToTwist f χ s) (hf : MultiplicativeDisk f)
    {K : ℝ} {D : ℕ}
    (h : ∃ᶠ X : ℝ in atTop, ∃ t : ℝ, |t| ≤ X^D ∧ Close f X K t) :
    (q:ℝ) ≤ K ∧ ∀ Y : ℝ, distSq f (twist χ s) Y ≤ K := by
  have hnear (Y ρ : ℝ) (hr : 0 < ρ) :
      (q:ℝ) ≤ K ∧ ∃ t, dist t s < ρ ∧ distSq f (twist χ t) Y ≤ K := by
    obtain ⟨X,⟨t,ht,hc⟩,hu,hl⟩ := (h.and_eventually
      ((ha ρ hr K D).and (eventually_ge_atTop Y))).exists
    obtain ⟨hq',hd,hg⟩ := hu t ht hc
    exact ⟨hq',t,by rwa [Real.dist_eq],(distance_mono hf χ t hl).trans hd⟩
  refine ⟨(hnear 0 1 one_pos).1,fun Y => ?_⟩
  by_contra! hlarge
  obtain ⟨ρ,hρ,h⟩ := Metric.eventually_nhds_iff.mp
    (((continuous_twist_distance f χ Y).continuousAt (x:=s)).eventually
      (lt_mem_nhds hlarge))
  obtain ⟨t,ht,hd⟩ := (hnear Y ρ hρ).2
  exact hd.not_gt (h ht)

theorem ConvergesToTwist.strong_iff {χ : DirichletCharacter ℂ q} {s : ℝ}
    (ha : ConvergesToTwist f χ s) (hf : MultiplicativeDisk f) (hq : 0 < q) :
    Strong f ↔ ∀ B : ℝ, ∃ Y : ℝ, B < distSq f (twist χ s) Y := by
  constructor
  · intro hs B
    obtain ⟨Y,hy,ht⟩ := ((hs q hq χ B).and (eventually_ge_atTop |s|)).exists
    exact ⟨Y,hy s ht⟩
  intro hu b hb ψ B
  let _ : NeZero b := ⟨hb.ne'⟩
  let K := max (b:ℝ) (B + 2 * ∑ p ∈ primes b, 1/(p:ℝ))
  by_contra h
  have hp : ∃ᶠ X : ℝ in atTop, ∃ t : ℝ, |t| ≤ X^1 ∧ Close f X K t := by
    refine (not_eventually.mp h).mono fun X hX => ?_
    push Not at hX
    obtain ⟨t,ht,hd⟩ := hX
    have hc := ψ.conductor_dvd_level
    refine ⟨t,by simpa using ht,ψ.conductor,Nat.pos_of_dvd_of_pos hc hb,
      (Nat.cast_le.mpr (Nat.le_of_dvd hb hc)).trans (le_max_left ..),
      ψ.primitiveCharacter,ψ.primitiveCharacter_isPrimitive,?_⟩
    have hv := replace_primitive (primeExtension hf) ψ (Y:=(b:ℝ)) le_rfl t X
    rw [dist_primeExtension,dist_primeExtension] at hv
    exact (hv.trans (add_le_add_left hd _)).trans (le_max_right ..)
  obtain ⟨Y,hY⟩ := hu K
  exact hY.not_ge ((ha.bound hf hp).2 Y)


theorem thin_convergence (hGRH : DirichletLNonvanishingRightOfHalf)
    (hf : MultiplicativeDisk f) (hq : 0 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {s : ℝ} (hthin : ThinDistance f (twist χ s)) :
    ConvergesToTwist f χ s :=
  fun _ hr => rigid_fits hGRH hf hq hχ hthin hr

/-- Allow bounded fits at arbitrarily large scales. The original
character and height then satisfy the same bounds on every prime prefix.
Neither the threshold for thinness nor the polynomial exponent is used
in the conclusion. -/
theorem rigid_distance (hGRH : DirichletLNonvanishingRightOfHalf)
    (hf : MultiplicativeDisk f) (hq : 0 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {s : ℝ} (hthin : ThinDistance f (twist χ s))
    {K : ℝ} {D : ℕ}
    (h : ∃ᶠ X : ℝ in atTop, ∃ t : ℝ, |t| ≤ X^D ∧ Close f X K t) :
    (q:ℝ) ≤ K ∧ ∀ Y : ℝ, distSq f (twist χ s) Y ≤ K :=
  (thin_convergence hGRH hf hq hχ hthin).bound hf h

/-- In the presence of a fixed primitive twist agreeing with the function
in logarithmic prime density, testing strong nonpretentiousness reduces
to testing unboundedness against that one twist. -/
theorem strong_iff_unbounded (hGRH : DirichletLNonvanishingRightOfHalf)
    (hf : MultiplicativeDisk f) (hq : 0 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {s : ℝ} (hthin : ThinDistance f (twist χ s)) :
    Strong f ↔ ∀ B : ℝ, ∃ Y : ℝ, B < distSq f (twist χ s) Y :=
  (thin_convergence hGRH hf hq hχ hthin).strong_iff hf hq

end
end AffineElliott
end
