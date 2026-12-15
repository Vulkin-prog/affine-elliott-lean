module

public import AffineElliott.DriftScales

/-! # Lemma 3.2 for every choice of candidate in a fixed box -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
open Chowla (Signal)
variable {A D α X z : ℝ} {H : ℕ → ℂ}

theorem subtraction_parameters (hα : 0 < α) (hu : α ≤ 1) :
    0 < subtractRate α ∧ 8*subtractRate α ≤ α ∧
    fitCost α + 7*subtractRate α ≤ (α/3)/16 ∧ subtractRate α ≤ α/120 := by
  unfold subtractRate fitCost
  refine ⟨by positivity,?_⟩
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- The oscillatory estimate in the second case of Lemma 3.2.
All quantifiers after X are uniform, including the choice of primitive fit. -/
theorem subtraction_estimate (hGRH : DirichletLNonvanishingRightOfHalf)
    (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D) (hA : 1 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : PhaseSite) (c : Candidate), s.admissible X α →
    c.fits s X D (fitCost α) →
    ∀ (b : ℕ) [NeZero b], (b:ℝ) ≤ (log X)^A → ∀ ψ : DirichletCharacter ℂ b,
    ∀ t : ℝ, |t| ≤ X^A → ∀ x : ℝ, 0 < x → |log x-log X| ≤ A*(log (log X))^2 →
    ‖tested ψ t x (s.residual X (splitScale X α) c.H)‖ ≤ 43000*x/(log X)^(subtractRate α) := by
  obtain ⟨hη,he,hε,hv⟩ := subtraction_parameters hα hu
  filter_upwards [far_saving hGRH hA hD (by positivity) hη he hε,short_modulus hA hα,
    frequency_room hA hα,tendsto_log_atTop.eventually_ge_atTop 1,
    drift_scales hα (show 0 < α/1000 by positivity) (by linarith)] with X hf hb ht hl hs
  intro s c had hc b h₀ hq ψ t hth x hx he'
  have hr := hs s had
  by_cases h : nearby c ψ t X
  · obtain ⟨a,e⟩ := hb b (NeZero.pos b) hq
    obtain ⟨u,v⟩ := ht x he'
    have hi := hc.near hr h.1 a e hx u (v _ hr.cutoff had.2 _ h.2)
    have hh : 1 ≤ driftScale X α := by linarith [hr.large]
    have hk : (log X)^(subtractRate α) ≤ (driftScale X α)^18 :=
      (rpow_le_rpow_of_exponent_le hl hv).trans (le_self_pow₀ hh (by decide))
    exact hi.trans (div_le_div_of_nonneg_left (by positivity)
      (rpow_pos_of_pos (by linarith) _) hk)
  · have hl' := zero_lt_one.trans_le hl
    refine (hf s c had hc (splitScale X α) le_rfl hr.nested b hq ψ t hth x hx he' h).trans ?_
    gcongr
    norm_num

theorem PhaseSite.amplitude_disk (s : PhaseSite) (X z : ℝ) (hH : Phase H) :
    ‖s.amplitude X z H‖ ≤ 1 := by
  by_cases h : 0 < X
  · exact s.amplitude_bound z hH h
  have e : ⌊X⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
  simp [PhaseSite.amplitude,tmean,e]

theorem PhaseSite.approx_bound (s : PhaseSite) (X z : ℝ) (hH : Phase H) (n : ℕ) :
    ‖s.approx X z H n‖ ≤ 1 := by
  by_cases h : n = 0
  · simp [PhaseSite.approx,positivePart,h]
  rw [PhaseSite.approx,norm_mul,positivePart,ite_eq_right h,
    (s.model_phase _ hH).2 _ (Nat.pos_of_ne_zero h),mul_one]
  exact s.amplitude_disk X z hH

theorem PhaseSite.residual_bound (s : PhaseSite) (X z : ℝ) (hH : Phase H) (n : ℕ) :
    ‖s.residual X z H n‖ ≤ 1 := by
  refine tested_bound (v:=s.value n) (a:=1) (w:=s.approx X z H n)
    (by rw [PhaseSite.residual,one_mul]) norm_one.le (s.bound n) (s.approx_bound X z hH n)

theorem PhaseSite.approx_acts (s : PhaseSite) (X : ℝ) (hH : Phase H) {d n : ℕ}
    (hd : 0 < d) (hz : (d:ℝ) ≤ z) (hn : 0 < n) :
    s.approx X z H (d*n) = s.f d * s.approx X z H n := by
  rw [PhaseSite.approx,positivePart,ite_eq_right (Nat.mul_pos hd hn).ne',PhaseSite.approx,
    positivePart,ite_eq_right hn.ne',(s.model_phase _ hH).1.2.2 _ _ hd hn,
    s.model_small hH hd hz,mul_left_comm]

theorem PhaseSite.residual_acts (s : PhaseSite) (X : ℝ) (hH : Phase H)
    (hzy : z ≤ s.cutoff) {d n : ℕ} (hd : 0 < d) (hz : (d:ℝ) ≤ z) (hn : 0 < n) :
    s.residual X z H (d*n) = s.f d * s.residual X z H n := by
  rw [PhaseSite.residual,s.acts hd (hz.trans hzy) hn,s.approx_acts _ hH hd hz hn,
    ← mul_sub,mul_div_assoc]
  rfl

@[instance_reducible] def PhaseSite.remainder (s : PhaseSite) (c : Candidate) (X α : ℝ) : Signal where
  value := s.residual X (splitScale X α) c.H
  phase := s.signal.phase
  bound := s.residual_bound X _ c.phase
  unit := s.signal.unit

/-- Lemma 3.2, second case. The first case is "no_fit_control". -/
theorem subtraction_control (hGRH : DirichletLNonvanishingRightOfHalf)
    {X : ℕ → ℝ} {s : ℕ → PhaseSite} {c : ℕ → Candidate}
    (hX : Tendsto X atTop atTop) (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    (hs : ∀ᶠ i in atTop, (s i).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, (c i).fits (s i) (X i) D (fitCost α)) :
    PrimeAction X (fun i => (s i).remainder (c i) (X i) α) (α/3) ∧
    TwistSavings X (fun i => (s i).remainder (c i) (X i) α) (subtractRate α) := by
  constructor
  · filter_upwards [hs,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1] with i hi hl p hp hz n hn
    have he : splitScale (X i) α ≤ (s i).cutoff :=
      (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hl (by linarith : α/3 ≤ α))).trans hi.1
    change (s i).residual _ (splitScale (X i) α) (c i).H (p*n) =
      (if p = 0 then 1 else (s i).f p) * _
    rw [ite_eq_right hp.ne_zero]
    exact (s i).residual_acts _ (c i).phase he hp.pos hz hn
  intro A hA
  refine ⟨43000,by norm_num,?_⟩
  filter_upwards [hs,hc,hX.eventually (subtraction_estimate hGRH hα hu hD hA)]
    with i hi hfit he b hb hq ψ t ht x hx h
  have hh := he _ _ hi hfit b hq ψ t ht x hx h
  simp only [tested,twist,← mul_assoc] at hh
  exact hh

end
end AffineElliott
end
