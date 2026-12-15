module

public import AffineElliott.Harmonic
public import Mathlib.Algebra.Order.Floor.Semifield

/-! # From a limiting dyadic eventFrequency to prefixes and moving harmonic windows -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


def eventFrequency (P : ℕ → Prop) (I : Finset ℕ) := ((I.filter P).card : ℝ) / I.card

def centeredEvent (P : ℕ → Prop) (d : ℝ) (n : ℕ) : ℂ :=
  (if P n then 1 else 0) - (d:ℂ)

def harmonicFrequency (P : ℕ → Prop) (U V : ℝ) :=
  (∑ n ∈ Ioc ⌊U⌋₊ ⌊V⌋₊ with P n, 1/(n:ℝ)) / mass ⌊U⌋₊ ⌊V⌋₊

def DyadDensity (P : ℕ → Prop) (d : ℝ) :=
  Tendsto (fun X : ℝ => eventFrequency P (Ioc ⌊X⌋₊ ⌊2*X⌋₊)) atTop (𝓝 d)

variable {P : ℕ → Prop} {d ε : ℝ}

theorem eventFrequency_range (P : ℕ → Prop) (I : Finset ℕ) : eventFrequency P I ∈ unitInterval := by
  unfold eventFrequency
  refine ⟨by positivity, ?_⟩
  rcases I.eq_empty_or_nonempty with h|h
  · simp [h]
  exact (div_le_one (Nat.cast_pos.mpr h.card_pos)).mpr (Nat.cast_le.mpr (card_filter_le _ _))

theorem dyad_density_range (hd : DyadDensity P d) : d ∈ unitInterval :=
  isClosed_Icc.mem_of_tendsto hd (Eventually.of_forall fun _ => eventFrequency_range _ _)

theorem centeredEvent_bound (hd : DyadDensity P d) (n : ℕ) : ‖centeredEvent P d n‖ ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := dyad_density_range hd
  unfold centeredEvent
  split
  · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr h₂)]
    exact sub_le_self _ h₁
  rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg h₁]
  exact h₂

theorem centeredEvent_sum (P : ℕ → Prop) (d : ℝ) (I : Finset ℕ) :
    ‖∑ n ∈ I, centeredEvent P d n‖ = dist (eventFrequency P I) d * (I.card:ℝ) := by
  rcases I.eq_empty_or_nonempty with h|h
  · simp [h]
  have hi : (I.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr h.card_pos).ne'
  simp only [centeredEvent, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.dist_eq, eventFrequency]
  conv_rhs => rhs; rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) I.card)]
  rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hi, mul_comm d]

theorem dyad_density_half (hd : DyadDensity P d) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ‖∑ n ∈ Ioc (N/2) N, centeredEvent P d n‖ ≤ ε * ((N:ℝ)-(N/2:ℕ)) := by
  have h : Tendsto (fun N : ℕ => (N:ℝ)/2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  filter_upwards [Metric.tendsto_nhds.mp (hd.comp h) ε he] with N hn
  have h₁ : ⌊(N:ℝ)/2⌋₊ = N/2 := by
    simpa using Nat.floor_div_natCast (N:ℝ) 2
  have h₂ : ⌊2*((N:ℝ)/2)⌋₊ = N := by rw [mul_div_cancel₀ _ (by norm_num),Nat.floor_natCast]
  simp only [Function.comp_apply,h₁,h₂] at hn
  rw [centeredEvent_sum]
  apply (mul_le_mul_of_nonneg_right hn.le (Nat.cast_nonneg _)).trans_eq
  rw [Nat.card_Ioc,Nat.cast_sub (by omega)]

theorem dyad_density_prefix (hd : DyadDensity P d) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ‖partialSum (centeredEvent P d) N‖ ≤ ε*N := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (dyad_density_half hd (half_pos he))
  have h (N : ℕ) : ‖partialSum (centeredEvent P d) N‖ ≤ B + ε/2*N := by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      by_cases ht : B < N
      · rw [prefix_split _ (show N/2 ≤ N by omega)]
        apply (norm_add_le _ _).trans
        apply (add_le_add (ih _ (Nat.div_lt_self (by omega) (by decide : 1 < 2)))
          (hB N ht.le)).trans_eq
        ring
      exact (prefix_norm (centeredEvent_bound hd) N).trans
        ((Nat.cast_le.mpr (le_of_not_gt ht)).trans (le_add_of_nonneg_right (by positivity)))
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ((B:ℝ)/(ε/2)))] with N hn
  exact (h N).trans (by linarith [(div_le_iff₀ (half_pos he)).mp hn])

theorem eventFrequency_prefix (hd : DyadDensity P d) :
    Tendsto (fun X : ℝ => eventFrequency P (Icc 1 ⌊X⌋₊)) atTop (𝓝 d) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [tendsto_nat_floor_atTop.eventually (dyad_density_prefix hd (half_pos hε)),
    eventually_ge_atTop (1:ℝ)] with X hx hX
  rw [partialSum, centeredEvent_sum] at hx
  have hi : (Icc 1 ⌊X⌋₊).card = ⌊X⌋₊ := by simp
  rw [hi] at hx
  exact (le_of_mul_le_mul_right hx (Nat.cast_pos.mpr (Nat.floor_pos.mpr hX))).trans_lt
    (half_lt_self hε)

theorem centeredEvent_log (P : ℕ → Prop) (d U V : ℝ) (hm : 0 < mass ⌊U⌋₊ ⌊V⌋₊) :
    logMean (centeredEvent P d) U V = (harmonicFrequency P U V : ℂ) - d := by
  have e (n : ℕ) : centeredEvent P d n / n =
      (if P n then (1:ℂ)/n else 0) - d*(1/(n:ℂ)) := by
    unfold centeredEvent
    split_ifs <;> ring
  rw [logMean, logSum, sum_congr rfl (fun n _ => e n), sum_sub_distrib, ← sum_filter,
    ← mul_sum, sub_div, harmonicFrequency]
  have ha : (∑ n ∈ Ioc ⌊U⌋₊ ⌊V⌋₊, (1:ℂ)/n) = (mass ⌊U⌋₊ ⌊V⌋₊:ℂ) := by
    simp [mass]
  rw [ha, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hm.ne')]
  simp

theorem eventFrequency_harmonic (hd : DyadDensity P d)
    {ι : Type} {l : Filter ι} {U V : ι → ℝ} (huv : ∀ᶠ i in l, U i ≤ V i)
    (hm : Tendsto (fun i => mass ⌊U i⌋₊ ⌊V i⌋₊) l atTop) :
    Tendsto (fun i => harmonicFrequency P (U i) (V i)) l (𝓝 d) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (dyad_density_prefix hd (half_pos hε))
  filter_upwards [huv,hm.eventually (eventually_gt_atTop ((2+(N:ℝ))/(ε/2))),
    hm.eventually (eventually_gt_atTop 0)] with i hi h h'
  have ht := large_mass (centeredEvent_bound hd) hi (half_pos hε) hN h
  rw [centeredEvent_log _ _ _ _ h', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  exact ht

end
end AffineElliott
end
