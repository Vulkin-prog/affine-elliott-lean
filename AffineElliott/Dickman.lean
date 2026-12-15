module

public import AffineElliott.DickmanIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The Dickman delay equation, uniqueness and the first interval -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory

def dickmanPrimitive (t : ℝ) := ∫ s in (0:ℝ)..t, dickman s

theorem dickman_eq_primitive (t : ℝ) :
    t * dickman t = dickmanPrimitive t - dickmanPrimitive (max (t-1) 0) := by
  rcases le_total t 1 with ht|ht
  · rw [max_eq_right (by linarith : t-1 ≤ 0), dickman_one ht, dickmanPrimitive, dickmanPrimitive,
      intervalIntegral.integral_same, sub_zero]
    have he : Set.EqOn dickman (fun _ => (1:ℝ)) (Set.uIcc 0 t) :=
      fun x hx => dickman_one (hx.2.trans (max_le zero_le_one ht))
    rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [max_eq_left (sub_nonneg.mpr ht), dickman_integral ht, dickmanPrimitive, dickmanPrimitive,
    intervalIntegral.integral_interval_sub_left dickman_antitone.intervalIntegrable
      dickman_antitone.intervalIntegrable]

@[fun_prop] theorem dickman_continuous : Continuous dickman := by
  have hc : Continuous dickmanPrimitive :=
    intervalIntegral.continuous_primitive (fun _ _ => dickman_antitone.intervalIntegrable) 0
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst t
    apply (continuousAt_const (y := (1:ℝ))).congr
    filter_upwards [gt_mem_nhds zero_lt_one] with u hu
    exact (dickman_one (le_of_lt hu)).symm
  have h : ContinuousAt (fun u => (dickmanPrimitive u -
      dickmanPrimitive (max (u-1) 0)) / u) t :=
    (hc.sub (hc.comp (show Continuous (fun u : ℝ => max (u-1) 0) by fun_prop))).continuousAt.div
      continuousAt_id ht
  apply h.congr
  filter_upwards [eventually_ne_nhds ht] with u hu
  rw [← dickman_eq_primitive, mul_div_cancel_left₀ _ hu]

theorem dickmanPrimitive_deriv (t : ℝ) : HasDerivAt dickmanPrimitive (dickman t) t :=
  intervalIntegral.integral_hasDerivAt_right dickman_antitone.intervalIntegrable
    (dickman_continuous.stronglyMeasurableAtFilter _ _) dickman_continuous.continuousAt

theorem dickman_deriv {t : ℝ} (ht : 1 < t) : HasDerivAt dickman (-dickman (t-1)/t) t := by
  have hn := (zero_lt_one.trans ht).ne'
  have h := ((dickmanPrimitive_deriv t).sub
    ((dickmanPrimitive_deriv (t-1)).comp t ((hasDerivAt_id' t).sub_const 1))).div
      (hasDerivAt_id' t) hn
  have he := dickman_eq_primitive t
  rw [max_eq_left (sub_nonneg.mpr ht.le)] at he
  simp only [Function.comp_apply, Pi.sub_apply, mul_one, ← he] at h
  rw [show ((dickman t-dickman (t-1))*t-t*dickman t)/t^2 = -dickman (t-1)/t by
    field_simp; ring] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with u hu
  have hg := dickman_eq_primitive u
  rw [max_eq_left (sub_nonneg.mpr (le_of_lt hu))] at hg
  simp only [Pi.div_apply, Pi.sub_apply, Function.comp_apply, ← hg,
    mul_div_cancel_left₀ _ (zero_lt_one.trans hu).ne']

theorem dickman_equation {t : ℝ} (ht : 1 < t) :
    t * deriv dickman t = -dickman (t-1) := by
  rw [(dickman_deriv ht).deriv, mul_div_cancel₀ _ (zero_lt_one.trans ht).ne']

theorem dickman_first {t : ℝ} (hl : 1 ≤ t) (hr : t ≤ 2) : dickman t = 1-log t := by
  rcases hl.eq_or_lt with rfl|hl
  · simp [dickman_one le_rfl]
  have h : ContinuousOn (fun x => dickman x + log x) (Set.Icc 1 t) :=
    dickman_continuous.continuousOn.add
      (continuousOn_log.mono (fun x hx => (zero_lt_one.trans_le hx.1).ne'))
  have hd (x : ℝ) (hx : x ∈ Set.Ioo 1 t) : HasDerivAt (fun y => dickman y + log y) 0 x := by
    have h' := (dickman_deriv hx.1).add (Real.hasDerivAt_log (zero_lt_one.trans hx.1).ne')
    rw [dickman_one (show x-1 ≤ 1 by linarith [hx.2]), neg_div, one_div, neg_add_cancel] at h'
    exact h'
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) hl h hd
  have h' := (div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hl.ne')
  rw [dickman_one (le_refl (1:ℝ)), log_one] at h'
  linarith

theorem dickman_unique {f : ℝ → ℝ} (hc : Continuous f)
    (h₀ : ∀ t ≤ 1, f t = 1)
    (hd : ∀ t > 1, HasDerivAt f (-f (t-1)/t) t) : f = dickman := by
  have h (n : ℕ) : ∀ t ≤ (n:ℝ)+1, f t = dickman t := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_add]
      exact fun t ht => (h₀ t ht).trans (dickman_one ht).symm
    | succ n ih =>
      intro t ht
      rw [Nat.cast_succ] at ht
      rcases le_or_gt t (n+1:ℝ) with h|h
      · exact ih _ h
      have h' (x : ℝ) (hx : x ∈ Set.Ioo (n+1:ℝ) t) :
          HasDerivAt (fun y => f y - dickman y) 0 x := by
        have hx' : 1 < x := by linarith [hx.1, Nat.cast_nonneg (α:=ℝ) n]
        have he := (hd x hx').sub (dickman_deriv hx')
        rw [ih _ (by linarith [hx.2]), sub_self] at he
        exact he
      obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) h
        (hc.sub dickman_continuous).continuousOn h'
      have hh := (div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr h.ne')
      simpa [ih _ le_rfl, sub_eq_zero] using hh
  funext t
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact h n t (by linarith)

end
end AffineElliott
end
