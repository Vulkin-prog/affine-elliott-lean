module

public import AffineElliott.ResidueRoots

/-! # Distance forced by a large product of good local factors -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k p : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {Z : Fin k → ℕ → ℂ}
    {S : Finset ℕ} {δ : ℝ}

theorem norm_one_add_quadratic (u : ℂ) : ‖1+u‖ ≤ 1 + u.re + ‖u‖^2/2 := by
  have h : ‖1+u‖^2 = 1 + 2*u.re + ‖u‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.one_re,
      Complex.add_im,Complex.one_im]
    ring
  linarith [sq_nonneg (‖1+u‖-1)]

theorem norm_sum_defect {u : Fin k → ℂ} (hu : ∀ i, ‖u i‖ = 1) :
    ‖∑ i, (u i - 1)‖ ≤ 2*k := by
  apply (norm_sum_le _ _).trans
  exact (sum_le_card_nsmul _ _ 2 (fun i _ =>
    (norm_sub_le _ _).trans (by rw [hu i,norm_one]; norm_num))).trans_eq (by simp [mul_comm])

theorem digit_norm (hp : p.Prime) (hr : SimpleRoots a b p)
    (hz : ∀ j, ‖Z j p‖ = 1) (j : Fin k) :
    ‖digitMean a b p Z‖ ≤ 1 - (1-(Z j p).re)/p + 2*(k:ℝ)^2/(p:ℝ)^2 := by
  have hp₀ : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hl (i) : 0 ≤ 1-(Z i p).re :=
    sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (hz i))
  have h : (∑ i, ((Z i p).re - 1)) ≤ (Z j p).re - 1 := by
    have hv := single_le_sum (f:=fun i => 1-(Z i p).re) (fun i _ => hl i) (mem_univ j)
    rw [sum_sub_distrib] at hv ⊢
    linarith
  rw [digit_formula hp hr]
  apply (norm_one_add_quadratic _).trans
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.re_sum,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp₀]
  simp only [Complex.sub_re,Complex.one_re]
  refine add_le_add ?_ ?_
  · rw [sub_eq_add_neg,← neg_div,neg_sub]
    exact add_le_add_right (div_le_div_of_nonneg_right h hp₀.le) _
  · calc
      _ ≤ (2*k/(p:ℝ))^2/2 := by
        gcongr
        exact norm_sum_defect (u:=fun i => Z i p) hz
      _ = _ := by ring

def lossConstant (a : Fin k → ℕ) (b : Fin k → ℤ) : ℝ :=
  2*(k:ℝ)^2 + 2*k*formSize a b

theorem prime_exp (ha : Forms a b) (hp : p.Prime) (hr : SimpleRoots a b p)
    (hz : ∀ j, ‖Z j p‖ = 1) (j : Fin k) :
    ‖primeMean a b p Z‖ ≤ exp (lossConstant a b * (1/(p:ℝ)^2) - (1-(Z j p).re)/p) := by
  apply le_trans _ (add_one_le_exp _)
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add (digit_error ha hp hz)
    (digit_norm hp hr hz j)).trans_eq ?_)
  unfold lossConstant
  ring

theorem good_product (ha : Forms a b) (hs : ∀ p ∈ S, p.Prime ∧ SimpleRoots a b p)
    (hz : ∀ j, ∀ p ∈ S, ‖Z j p‖ = 1) (j : Fin k) :
    ‖∏ p ∈ S, primeMean a b p Z‖ ≤
    exp (lossConstant a b - ∑ p ∈ S, (1-(Z j p).re)/p) := by
  have h := square_reciprocal_tail one_pos (P:=S) (fun p hp => (hs p hp).1.one_lt)
  have h₁ : 0 ≤ lossConstant a b := by unfold lossConstant; positivity
  rw [norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun p hp => prime_exp ha (hs p hp).1 (hs p hp).2 (fun l => hz l p hp) j)).trans ?_
  rw [← exp_sum,exp_le_exp,sum_sub_distrib,← mul_sum]
  gcongr
  exact mul_le_of_le_one_right h₁ (by simpa using h)

theorem good_distance (ha : Forms a b) (hδ : 0 < δ)
    (hs : ∀ p ∈ S, p.Prime ∧ SimpleRoots a b p)
    (hz : ∀ j, ∀ p ∈ S, ‖Z j p‖ = 1)
    (hm : δ ≤ ‖∏ p ∈ S, primeMean a b p Z‖) (j : Fin k) :
    ∑ p ∈ S, (1-(Z j p).re)/p ≤ lossConstant a b - log δ := by
  linarith only [(log_le_iff_le_exp hδ).mpr (hm.trans (good_product ha hs hz j))]

end
end AffineElliott
end
