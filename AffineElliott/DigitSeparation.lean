module

public import AffineElliott.BandCycle

/-! # A summable comparison between shared and independent residue digits -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


theorem prod_linear_error {ι : Type*} (u : ι → ℂ) (h : ∀ i, ‖u i‖ ≤ 1)
    (S : Finset ι) :
    ‖(∏ i ∈ S, u i) - (1 + ∑ i ∈ S, (u i - 1))‖ ≤ (∑ i ∈ S, ‖u i - 1‖)^2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have h0 : ‖(∏ j ∈ S, u j) - 1‖ ≤ ∑ j ∈ S, ‖u j - 1‖ := by
      simpa only [prod_const_one] using prod_change (g:=fun _ => (1:ℂ)) (f:=u) S
        (fun j _ => h j) (fun _ _ => norm_one.le)
    rw [prod_insert hi,sum_insert hi,sum_insert hi,
      show u i * (∏ j ∈ S, u j) - (1 + (u i - 1 + ∑ j ∈ S, (u j - 1))) =
        ((∏ j ∈ S, u j) - (1 + ∑ j ∈ S, (u j - 1))) +
           (u i - 1) * ((∏ j ∈ S, u j) - 1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    refine (add_le_add ih (mul_le_mul_of_nonneg_left h0 (norm_nonneg _))).trans ?_
    nlinarith [mul_nonneg (norm_nonneg (u i - 1)) (sum_nonneg (s:=S)
      (f:=fun j => ‖u j - 1‖) (fun _ _ => norm_nonneg _))]

def expectedDigit (p : ℕ) (v : ℂ) := 1 + (v - 1) / p

variable {k p W : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {Z : Fin k → ℕ → ℂ} {v : ℂ} {z : ℝ}

theorem expectedDigit_bound (hp : 0 < p) (hv : ‖v‖ ≤ 1) : ‖expectedDigit p v‖ ≤ 1 := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have he : expectedDigit p v = ((↑((p:ℝ)-1) : ℂ) + v)/p := by
    rw [expectedDigit]
    push_cast
    have hp0 : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    field_simp
    ring
  rw [he,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hp')]
  linarith

theorem digitMean_bound (a : Fin k → ℕ) (b : Fin k → ℤ) (hp : p.Prime)
    (hZ : ∀ j, ‖Z j p‖ ≤ 1) : ‖digitMean a b p Z‖ ≤ 1 :=
  cycle_norm hp.pos (product_disk (Weight.unit p) (fun j => digit_disk (hZ j) p) a b).2

theorem digit_independence (hp : p.Prime) (hr : SimpleRoots a b p)
    (hZ : ∀ j, ‖Z j p‖ ≤ 1) :
    ‖digitMean a b p Z - ∏ j, expectedDigit p (Z j p)‖ ≤
      (2*(k:ℝ))^2 * (1/(p:ℝ)^2) := by
  let u := fun j => expectedDigit p (Z j p)
  have he : digitMean a b p Z = 1 + ∑ j, (u j - 1) := by
    rw [digit_formula hp hr,sum_div]
    simp [u,expectedDigit]
  rw [he,norm_sub_rev]
  apply (prod_linear_error u (fun j => expectedDigit_bound hp.pos (hZ j)) univ).trans
  have hs : (∑ j, ‖u j - 1‖) ≤ k*(2/(p:ℝ)) := by
    refine (sum_le_card_nsmul _ _ (2/(p:ℝ)) fun j _ => ?_).trans_eq (by simp)
    simp only [u,expectedDigit,add_sub_cancel_left,norm_div,Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hZ j])
  exact (pow_le_pow_left₀ (by positivity) hs 2).trans_eq (by ring)

def bandScalar (W : ℕ) (z : ℝ) (f : ℕ → ℂ) : ℂ :=
  ∏ p ∈ primeBand W z, expectedDigit p (f p)

theorem bandScalar_bound {f : ℕ → ℂ} (hf : MultiplicativeDisk f) (W : ℕ) (z : ℝ) :
    ‖bandScalar W z f‖ ≤ 1 := by
  refine prod_unit_bound fun p hp => ?_
  have h : p.Prime := (mem_filter.mp (mem_sdiff.mp hp).1).2
  exact expectedDigit_bound h.pos (hf.2.1 _ h.pos)

theorem band_independence (hW : 0 < W) (hz : (W:ℝ) ≤ z)
    (hr : ∀ p : ℕ, W < p → p.Prime → SimpleRoots a b p)
    (hZ : ∀ j, MultiplicativeDisk (Z j)) :
    ‖(∏ p ∈ primeBand W z, digitMean a b p Z) -
       ∏ j, bandScalar W z (Z j)‖ ≤ (2*(k:ℝ))^2 * (1/(W:ℝ)) := by
  have hp (p) (h : p ∈ primeBand W z) := (mem_primeBand hz).mp h
  unfold bandScalar
  rw [prod_comm (s:=univ)]
  apply (prod_change _ (fun p h => digitMean_bound _ _ (hp p h).1
    (fun j => (hZ j).2.1 _ (hp p h).1.pos)) (fun p h => prod_unit_bound fun j _ =>
      expectedDigit_bound (hp p h).1.pos ((hZ j).2.1 _ (hp p h).1.pos))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (square_reciprocal_tail hW (fun p h => (hp p h).2.1)) (sq_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun p h => digit_independence (hp p h).1
    (hr p (hp p h).2.1 (hp p h).1) (fun j => (hZ j).2.1 _ (hp p h).1.pos)

end
end AffineElliott
end
