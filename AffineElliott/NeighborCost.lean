module

public import AffineElliott.TwoSlow

/-! # A first-order bound for a pair of consecutive valuations -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace RoughPair
variable {p N : ℕ} {u : ℂ}

def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

theorem hit_sum (hp : 0 < p) (hn : p ∣ N) (h : ℕ) :
    (∑ n ∈ Ico N (N+N), hit p (n+h)) ≤ N/(p:ℝ) := by
  have ht : Function.Periodic (hit p) N := by
    intro x
    simp [hit,Nat.dvd_add_left hn]
  calc
    _ = ∑ n ∈ range N, hit p (N+h+n) := by
      rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
      exact sum_congr rfl fun n _ => by congr 1; omega
    _ = ∑ n ∈ range N, hit p (1+n) := (periodic_shift_sum ht _).trans (periodic_shift_sum ht _).symm
    _ = ∑ n ∈ Ioc 0 N, hit p n := by
      have e : Ioc 0 N = Ico 1 (1+N) := by ext i; simp; omega
      rw [e,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    _ ≤ _ := multiples_sum N hp

theorem point_loss (hp : p.Prime) (hu : ‖u‖ = 1) {n : ℕ} (hn : 0 < n) :
    1 - (valuationPhase p u n).re ≤ (1-u.re) * hit p n + 2 * hit (p^2) n := by
  by_cases hd : p ∣ n
  · have h₁ := hp.factorization_pos_of_dvd hn.ne' hd
    by_cases hs : p^2 ∣ n
    · have h₂ := (Complex.abs_re_le_norm (valuationPhase p u n)).trans_eq ((valuation_phase _ hu).2 _ hn)
      have h₃ := (Complex.re_le_norm u).trans_eq hu
      simp only [hit,ite_eq_left hd,ite_eq_left hs]
      linarith [(abs_le.mp h₂).1]
    have h₂ := mt (hp.pow_dvd_iff_le_factorization hn.ne').mpr hs
    have h₃ : n.factorization p = 1 := by omega
    simp [hit,valuationPhase,hd,hs,h₃]
  have h₂ : ¬p^2 ∣ n := fun e => hd (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) e)
  simp [hit,valuationPhase,hd,h₂,Nat.factorization_eq_zero_of_not_dvd hd]

theorem local_sum (hp : p.Prime) (hu : ‖u‖ = 1) (hn : p^2 ∣ N) (hx : 0 < N) (h : ℕ) :
    (∑ n ∈ Ico N (N+N), (1 - (valuationPhase p u (n+h)).re)) ≤
      (1-u.re) * (N/(p:ℝ)) + 2 * (N/(p:ℝ)^2) := by
  have hd := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hn
  have hl := hit_sum (pow_pos hp.pos 2) hn h
  rw [Nat.cast_pow] at hl
  have hh : 0 ≤ 1-u.re := sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq hu)
  apply (sum_le_sum fun n hmem => point_loss hp hu
    (show 0 < n+h from (hx.trans_le (mem_Ico.mp hmem).1).trans_le (Nat.le_add_right n h))).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (hit_sum hp.pos hd h) hh)
    (mul_le_mul_of_nonneg_left hl (by norm_num))

theorem split_neighbors (hp : p.Prime) (u v : ℂ) (n : ℕ) :
    1 - (valuationPhase p u n * valuationPhase p v (n+1)).re =
      (1 - (valuationPhase p u n).re) + (1 - (valuationPhase p v (n+1)).re) := by
  by_cases hn : p ∣ n
  · have h : ¬p ∣ n+1 := fun e => hp.not_dvd_one ((Nat.dvd_add_right hn).mp e)
    simp [valuationPhase,Nat.factorization_eq_zero_of_not_dvd h]
  simp [valuationPhase,Nat.factorization_eq_zero_of_not_dvd hn]

end RoughPair

end
end AffineElliott
end
