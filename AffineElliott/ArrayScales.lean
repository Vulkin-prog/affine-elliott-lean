module

public import AffineElliott.Outer

/-! # Transferring twist estimates to all bases used by the length argument -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla (Signal signalAt rot)
open Chowla.Ladder (Spot R Zone TestsAt arrays)
open Chowla.Terminal (rate)

variable {X : ℕ → ℝ} {s : ℕ → Signal} {γ c : ℝ}

/-- At nearby bases every fixed set of terminal savings is absorbed by a
single power of the outer logarithm. -/
theorem nearby_rates (A : ℕ) {C : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, ∀ x : ℝ, 1 < x → 0 ≤ R x → |log x - log X| ≤ A * R X →
    ∀ k : ℕ, k ≤ A → C * rate x k ≤ (log X)^c := by
  have h : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Iic A, rate x k < exp ((c/4)*R x) :=
    (eventually_all_finset _).mpr fun k _ => Chowla.Terminal.rate_lt_exp k (by positivity)
  obtain ⟨b,hb⟩ := eventually_atTop.mp h
  filter_upwards [nearby_logs A, tendsto_log_atTop.eventually_ge_atTop (2*b),
    tendsto_log_atTop.eventually_gt_atTop 0,
    Chowla.Ladder.R_tendsto.eventually_ge_atTop (2 * log C / c)] with X hN hl hX hcX
  intro x hx _ hd k hk
  obtain ⟨h₁,_,h₂⟩ := hN x hx hd
  have hbx : b ≤ x := by linarith [Real.log_le_self (zero_le_one.trans hx.le)]
  refine (mul_le_mul_of_nonneg_left (hb x hbx k (mem_Iic.mpr hk)).le hC.le).trans ?_
  rw [rpow_def_of_pos hX]
  calc
    _ = exp (log C + c/4*R x) := by rw [exp_add, exp_log hC]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      change _ ≤ R X * c
      linarith [(div_le_iff₀ hc).mp hcX,mul_le_mul_of_nonneg_left h₂ hc.le]

theorem signal_twist_sum (σ : Signal) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (m : ℕ) :
    (∑ n ∈ Ioc 0 m, @signalAt σ n * χ n * (n:ℂ)^((t:ℂ)*Complex.I)) =
      ∑ n ∈ Ioc 0 m, σ.value n * χ n * (n:ℂ)^((t:ℂ)*Complex.I) := by
  exact sum_congr rfl fun n hn => by simp [signalAt,(mem_Ioc.mp hn).1.ne']

/-- The input for the raising and terminal steps follows uniformly from
the two hypotheses of Proposition 2.1 at the original scale. -/
theorem array_zone (hX : Tendsto X atTop atTop) (hγ : 0 < γ) (hp : PrimeAction X s γ)
    (hc : 0 < c) (ht : TwistSavings X s c) (A : ℕ) :
    ∀ᶠ i in atTop, Zone A ⟨s i,X i⟩ := by
  let B := 3*(A:ℝ)+1
  have hB : 1 ≤ B := by unfold B; linarith [Nat.cast_nonneg (α:=ℝ) A]
  have hB' : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨C,hC,h⟩ := ht B hB
  filter_upwards [hp,h,hX.eventually (nearby_logs A),
    hX.eventually (nearby_rates A hC hc),
    hX.eventually (eventually_log_multiple hγ hB'),
    (Chowla.Ladder.R_tendsto.comp hX).eventually_ge_atTop 1,
    hX.eventually_gt_atTop 1] with i hact htw hnear hrate hd hR hx'
  change 1 ≤ R (X i) at hR
  have hL := log_pos hx'
  have h₀ := zero_lt_one.trans hx'
  let _ : Signal := s i
  intro x hx hr he
  change |log x - log (X i)| ≤ A * R (X i) at he
  change TestsAt A x
  obtain ⟨_,h₁,h₂⟩ := hnear x hx he
  have hA : 0 ≤ (A:ℝ) := by positivity
  have h₃ : A * R x + A * R (X i) ≤ B * R (X i) := by
    unfold B
    linarith [mul_le_mul_of_nonneg_left h₂ hA]
  have h₄ := (le_add_of_nonneg_right (mul_nonneg hA (zero_le_one.trans hR))).trans h₃
  constructor
  · intro p hpr hlog n
    have hb : (p:ℝ) ≤ exp ((log (X i))^γ) := by
      have hpos : (0:ℝ) < p := by exact_mod_cast hpr.pos
      exact (Real.log_le_iff_le_exp hpos).mp (hlog.trans (h₄.trans hd))
    by_cases hn : n = 0
    · simp [hn,signalAt]
    have hpn := Nat.mul_ne_zero hpr.ne_zero hn
    simpa only [signalAt,rot,ite_eq_right hn,ite_eq_right hpn] using
      hact p hpr hb n (Nat.pos_of_ne_zero hn)
  · intro k hk q hq hlog χ t ht' y hy hxy
    have hq' : (q:ℝ) ≤ (log (X i))^B := by
      apply (log_le_log_iff (by exact_mod_cast NeZero.pos q) (by positivity)).mp
      rw [log_rpow hL]
      exact hlog.trans h₄
    have ht'' : x ^ A ≤ (X i)^B := by
      apply (log_le_log_iff (pow_pos (zero_lt_one.trans hx) _) (by positivity)).mp
      rw [log_pow,log_rpow h₀]
      unfold B
      linarith [mul_le_mul_of_nonneg_left h₁ hA,mul_nonneg hA hL.le]
    have hy' : |log y - log (X i)| ≤ B * R (X i)^2 :=
      (abs_sub_le _ (log x) _).trans (((add_le_add hxy he).trans h₃).trans
        (mul_le_mul_of_nonneg_left (le_self_pow₀ hR (by decide : 2 ≠ 0)) hB'.le))
    have hmain := htw q hq' χ t (ht'.trans ht'') y hy hy'
    have hpow := hrate x hx hr he k hk
    have hpos : 0 < (log (X i))^c := by positivity
    rw [signal_twist_sum]
    refine (mul_le_mul_of_nonneg_right hmain (Chowla.Terminal.rate_pos _ _).le).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ hpos]
    linarith [mul_le_mul_of_nonneg_left hpow hy.le]

/-- Joint convergence in scale and estimates. The function used inside
a given argument is indexed by i everywhere, including at the changed bases. -/
theorem tendsto_arrays (h : ArrayControl X s) :
    Tendsto (fun i => (⟨s i,X i⟩ : Spot)) atTop arrays := by
  obtain ⟨hX,⟨γ,hγ,hp⟩,c,hc,ht⟩ := h
  apply tendsto_iff_forall_eventually_mem.mpr
  intro U hU
  obtain ⟨A,hA⟩ := Chowla.Ladder.arrays_iff.mp (show ∀ᶠ d in arrays, d ∈ U from hU)
  have hz : ∀ᶠ i in atTop, ∀ a ∈ Iic A, Zone a ⟨s i,X i⟩ :=
    (eventually_all_finset _).mpr fun a _ => array_zone hX hγ hp hc ht a
  filter_upwards [hX.eventually_ge_atTop A,hz] with i hi ha
  exact hA _ ⟨hi,fun a h => ha a (mem_Iic.mpr h)⟩

end
end AffineElliott
end
