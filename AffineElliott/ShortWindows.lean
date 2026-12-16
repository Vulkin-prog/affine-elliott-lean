module

public import AffineElliott.OneArray

/-! # A single finite test in a polylogarithmic window -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla (Signal signalAt rot)
open Chowla.Ladder (Spot R Zone TestsAt arrays R_tendsto)
open Chowla.Terminal (rate rate_pos rate_mono)
variable {x y : ℝ} {A k : ℕ} {σ : Signal}

/-- The phase identities at an initial segment of the primes. -/
def ActsTo (σ : Signal) (D : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℝ) ≤ D →
    ∀ n : ℕ, 0 < n → σ.value (p*n) = σ.phase p * σ.value n

/-- An individual twisted sum at scale y. -/
def prefixTwist (σ : Signal) {q : ℕ} (χ : DirichletCharacter ℂ q) (t y : ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 ⌊y⌋₊, σ.value n * χ n * (n:ℂ)^((t:ℂ)*Complex.I)

/-- The test only probes y between x/(log x)^A and x*(log x)^A.
The required saving is exp(-(log log log x)^A). -/
def ShortTestAt (x : ℝ) (σ : Signal) (A : ℕ) : Prop :=
  ∀ q : ℕ, [NeZero q] → (q:ℝ) ≤ (log x)^A →
  ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ x^A →
  ∀ y : ℝ, 0 < y → |log y - log x| ≤ A * R x →
    ‖prefixTwist σ χ t y‖ * rate x A ≤ y

theorem short_rate_bound (hr : 2 ≤ log (R x)) (hr' : 0 < R x)
    (hy : 1 ≤ R y) (hy' : R y ≤ 2 * R x) (hk : 2*k ≤ A) :
    rate y k ≤ rate x A := by
  have h : 0 ≤ log (R y) := log_nonneg hy
  have he : log (R y) ≤ (log (R x))^2 := by
    have hw := log_le_log (zero_lt_one.trans_le hy) hy'
    rw [log_mul (by norm_num) hr'.ne'] at hw
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact le_trans (exp_le_exp.mpr (by rw [pow_mul]; exact pow_le_pow_left₀ h he k) :
    rate y k ≤ rate x (2*k)) (rate_mono (by linarith) hk)

theorem short_zone (a : ℕ) : ∀ᶠ x : ℝ in atTop, ∀ A : ℕ, 3*a ≤ A →
    ∀ σ : Signal, ActsTo σ ((log x)^A) → ShortTestAt x σ A →
    Zone a ⟨σ,x⟩ := by
  filter_upwards [nearby_logs a, (tendsto_log_atTop.comp R_tendsto).eventually_ge_atTop 2,
    R_tendsto.eventually_gt_atTop 0, tendsto_log_atTop.eventually_ge_atTop (2*exp 1),
    eventually_gt_atTop 1] with x hlog hr hR hL hx
  intro A hA σ hp ht y hy _ hd
  change |log y - log x| ≤ a * R x at hd
  change @TestsAt σ a y
  obtain ⟨h₁,h₂,h₃⟩ := hlog y hy hd
  have hr' : 1 ≤ R y := by
    have hw := log_le_log (exp_pos 1) (show exp 1 ≤ log y by linarith)
    rwa [log_exp] at hw
  have ha : 3*(a:ℝ) ≤ A := by exact_mod_cast hA
  have htotal : a * R y + a * R x ≤ A * R x := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) a]
  have bound (p : ℕ) (hpos : 0 < p) (h : log p ≤ a * R y) : (p:ℝ) ≤ (log x)^A := by
    have hl := log_pos hx
    apply (log_le_log_iff (by exact_mod_cast hpos) (pow_pos hl _)).mp
    rw [log_pow]
    change _ ≤ (A:ℝ) * R x
    exact h.trans ((le_add_of_nonneg_right (by positivity)).trans htotal)
  constructor
  · intro p hpr hlog' n
    by_cases hn : n = 0
    · simp [hn,signalAt]
    have hpn := Nat.mul_ne_zero hpr.ne_zero hn
    simpa only [signalAt,rot,ite_eq_right hn,ite_eq_right hpn] using
      hp p hpr (bound p hpr.pos hlog') n (Nat.pos_of_ne_zero hn)
  intro k hk q hq hlog' χ t ht' z hz hzy
  have hh : y^a ≤ x^A := by
    apply (log_le_log_iff (pow_pos (by linarith) _) (pow_pos (by linarith) _)).mp
    rw [log_pow,log_pow]
    nlinarith [Nat.cast_nonneg (α:=ℝ) a, log_pos hx]
  have hdist := (abs_sub_le (log z) (log y) (log x)).trans ((add_le_add hzy hd).trans htotal)
  have H := ht q (bound q (NeZero.pos _) hlog') χ t (ht'.trans hh) z hz hdist
  rw [signal_twist_sum]
  exact (mul_le_mul_of_nonneg_left (short_rate_bound hr hR hr' h₃ (by omega : 2*k ≤ A))
    (norm_nonneg _)).trans H

/-- The range parameter can go to infinity arbitrarily slowly. -/
theorem short_limit {X : ℕ → ℝ} {s : ℕ → Signal} {N : ℕ → ℕ}
    (hx : Tendsto X atTop atTop) (hn : Tendsto N atTop atTop)
    (hp : ∀ᶠ i in atTop, ActsTo (s i) ((log (X i))^(N i)))
    (ht : ∀ᶠ i in atTop, ShortTestAt (X i) (s i) (N i)) :
    ArrayLimit X s := by
  apply tendsto_iff_forall_eventually_mem.mpr
  intro U hU
  obtain ⟨A,hA⟩ := Chowla.Ladder.arrays_iff.mp (show ∀ᶠ d in arrays, d ∈ U from hU)
  have hz : ∀ᶠ i in atTop, ∀ a ∈ Iic A, Zone a ⟨s i,X i⟩ := by
    apply (eventually_all_finset _).mpr
    intro a _
    filter_upwards [hx.eventually (short_zone a), hn.eventually_ge_atTop (3*a), hp, ht]
      with i hi hN h₁ h₂
    exact hi (N i) hN (s i) h₁ h₂
  filter_upwards [hx.eventually_ge_atTop A,hz] with i hi ha
  exact hA _ ⟨hi, fun a h => ha a (mem_Iic.mpr h)⟩

/-- A witness to failure of one of the short-window estimates. -/
def LargeTwistAt (x : ℝ) (σ : Signal) (A : ℕ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ (log x)^A ∧
  ∃ χ : DirichletCharacter ℂ q, ∃ t : ℝ, |t| ≤ x^A ∧
  ∃ y : ℝ, 0 < y ∧ |log y - log x| ≤ A * R x ∧
    y < ‖prefixTwist σ χ t y‖ * rate x A

theorem large_iff_not_short : LargeTwistAt x σ A ↔ ¬ ShortTestAt x σ A := by
  constructor
  · rintro ⟨q,hq,hq',χ,t,ht,y,hy,hy',h⟩ hw
    let _ : NeZero q := ⟨hq.ne'⟩
    exact h.not_ge (hw q hq' χ t ht y hy hy')
  intro h
  by_contra hn
  apply h
  intro q _ hq χ t ht y hy hy'
  exact le_of_not_gt fun hh => hn ⟨q,NeZero.pos _,hq,χ,t,ht,y,hy,hy',hh⟩

/-- Outside the distinguished site, exact prime dilations up to a
threshold tending to infinity give all the fixed dilations. -/
theorem acts_to_fixed {s : ℕ → Signal} {D : ℕ → ℝ} (hd : Tendsto D atTop atTop)
    (hp : ∀ᶠ i in atTop, ActsTo (s i) (D i)) :
    ∃ ω, FixedDilations (fun i => (s i).value) ω := by
  apply fixed_action_of_primes
  intro p hp'
  refine ⟨fun i => (s i).phase p,?_⟩
  filter_upwards [hp,hd.eventually_ge_atTop (p:ℝ)] with i hi h
  exact ⟨(s i).unit p,hi p hp' h⟩

end
end AffineElliott
end
