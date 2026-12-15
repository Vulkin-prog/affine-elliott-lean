module

public import Chowla.Tuning.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Uniform simultaneous approximation on finitely many primes

The time bound can be extremely large. It is independent of the target
phases, which is essential when the row changes at every cutoff.
-/
@[expose] public noncomputable section
open Finset Filter
open scoped Topology
namespace Chowla.Tuning
open PrimeTwist.Spectrum

private lemma choose_power (d : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ k : ℕ, ((k:ℝ)+1)^d * r^k < 1 := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one d hr hr').const_mul ((2:ℝ)^d)
  rw [mul_zero] at h
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop 1).and (h.eventually (gt_mem_nhds zero_lt_one))).exists
  refine ⟨k,lt_of_le_of_lt ?_ hk'⟩
  have hx : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) d) (by positivity)

private lemma miss {x y : ℂ} {δ : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hd : 0 < δ) (hd' : δ ≤ 1) (h : δ ≤ ‖x-y‖) : ‖x+y‖ ≤ (1-δ^2/8)*2 := by
  have e := parallelogram_law_with_norm ℂ x y
  rw [hx,hy] at e
  have ht : 0 ≤ 1-δ^2/8 := by nlinarith
  have he : ‖x+y‖^2 ≤ ((1-δ^2/8)*2)^2 := by
    nlinarith only [e,pow_le_pow_left₀ hd.le h 2,sq_nonneg (δ^2)]
  nlinarith only [he,ht,norm_nonneg (x+y)]

private lemma small_amplitude {P : Finset ℕ} {z : ℕ → ℂ} {δ : ℝ}
    (hz : ∀ p ∈ P, ‖z p‖ = 1) (hd : 0 < δ) (hd' : δ ≤ 1) (k : ℕ) (t : ℝ)
    (h : ∃ p ∈ P, δ ≤ ‖osc t (Real.log p) - z p‖) :
    ‖amplitude P z k t‖ ≤ (1-δ^2/8)^k * ((2:ℝ)^k)^P.card := by
  obtain ⟨p,hp,he⟩ := h
  let q : P := ⟨p,hp⟩
  have hr : 0 ≤ 1-δ^2/8 := by nlinarith
  rw [amplitude,norm_prod, ← mul_prod_erase _ _ (mem_univ q)]
  have hb : ((2:ℝ)^k)^P.card = ∏ _ : P, (2:ℝ)^k := by simp
  rw [hb, ← mul_prod_erase _ (fun _ => (2:ℝ)^k) (mem_univ q), ← mul_assoc]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [norm_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (miss (norm_osc ..) (hz _ hp) hd hd' he) k
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (by positivity) ((norm_add_le ..).trans (by rw [norm_osc,hz _ i.property]; norm_num)) _

/-- Kronecker approximation at logarithms of primes with a common height
threshold for *all* assignments of unit complex values. -/
theorem uniform {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ z : ℕ → ℂ, (∀ p ∈ P, ‖z p‖ = 1) →
      ∃ t : ℝ, |t| ≤ T ∧ ∀ p ∈ P, ‖osc t (Real.log p) - z p‖ < δ := by
  let r := 1-δ^2/8
  have hr : 0 ≤ r := by dsimp [r]; nlinarith
  have hr' : r < 1 := by dsimp [r]; nlinarith
  obtain ⟨k,hk⟩ := choose_power P.card hr hr'
  obtain ⟨T,hT,h⟩ := ((eventually_ge_atTop 0).and
    (coefficient (indices P k) frequency (frequency_inj hp))).exists
  refine ⟨T,hT,fun z hz => ?_⟩
  by_contra! hw
  let B := ((2:ℝ)^k)^P.card
  have hb (t : ℝ) (ht : |t| ≤ T) :
      ‖∑ v ∈ indices P k, coeff z k v * osc t (frequency v)‖ ≤ r^k * B := by
    rw [← expand hp]
    exact small_amplitude hz hd hd' k t (hw t ht)
  have hh : B ≤ ∑ _ ∈ indices P k, r^k * B :=
    (coeff_mass hp z hz k).trans (sum_le_sum fun i hi => h i hi (coeff z k) _ hb)
  rw [sum_const,indices_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,← mul_assoc] at hh
  exact (not_lt_of_ge hh) (mul_lt_of_lt_one_left (by dsimp [B]; positivity) hk)

end Chowla.Tuning
