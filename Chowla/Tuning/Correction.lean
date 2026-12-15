module

public import Chowla.Tuning.Uniform
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp

/-! # Exact phase correction on a finite prime set

The aggregate error is controlled using the valuations of a factorial.
No upper bound on any individual valuation is needed.
-/
@[expose] public noncomputable section
open Finset
namespace Chowla.Tuning
open PrimeTwist.Spectrum

def base (t : ℝ) (n : ℕ) : ℂ := osc t (Real.log n)

@[simp] theorem norm_base (t : ℝ) (n : ℕ) : ‖base t n‖ = 1 := norm_osc ..

def correction (P : Finset ℕ) (r : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∏ p ∈ P, (r p)^n.factorization p

def tuned (P : Finset ℕ) (z : ℕ → ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  base t n * correction P (fun p => z p / base t p) n

variable {P : Finset ℕ} {r z : ℕ → ℂ} {p n : ℕ} {t δ : ℝ}

theorem correction_unit (hr : ∀ p ∈ P, ‖r p‖ = 1) (n : ℕ) :
    ‖correction P r n‖ = 1 := by
  rw [correction,norm_prod]
  exact prod_eq_one fun i hi => by rw [norm_pow,hr i hi,one_pow]

theorem tuned_unit (hz : ∀ p ∈ P, ‖z p‖ = 1) (t : ℝ) (n : ℕ) :
    ‖tuned P z t n‖ = 1 := by
  rw [tuned,norm_mul,norm_base,one_mul]
  exact correction_unit (fun p hp => by simp [hz p hp]) n

theorem correction_prime (hp : p.Prime) (h : p ∈ P) (hn : 0 < n) (r : ℕ → ℂ) :
    correction P r (p*n) = r p * correction P r n := by
  simp only [correction, Nat.factorization_mul hp.ne_zero hn.ne',Finsupp.add_apply,pow_add,
    prod_mul_distrib]
  congr 1
  rw [prod_eq_single_of_mem p h]
  · simp [hp.factorization_self]
  intro q _ hnq
  rw [hp.factorization,Finsupp.single_eq_of_ne hnq,pow_zero]

theorem tuned_prime (hp : p.Prime) (h : p ∈ P) (hn : 0 < n) (z : ℕ → ℂ) (t : ℝ) :
    tuned P z t (p*n) = z p * tuned P z t n := by
  have he : base t (p*n) = base t p * base t n := by
    rw [base, Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hp.ne_zero)
      (Nat.cast_ne_zero.mpr hn.ne'),osc_add]
    rfl
  have h₀ : base t p ≠ 0 := norm_ne_zero_iff.mp (by simp)
  rw [tuned,he,correction_prime hp h hn,tuned]
  field_simp

lemma mul_unit_diff {x y : ℂ} (hx : ‖x‖ = 1) :
    ‖x*y-1‖ ≤ ‖x-1‖ + ‖y-1‖ := by
  have h := dist_triangle (x*y) x 1
  simp only [dist_eq_norm] at h
  refine h.trans ?_
  rw [show x*y-x = x*(y-1) by ring, norm_mul,hx,one_mul,add_comm]

lemma pow_unit_diff {x : ℂ} (hx : ‖x‖ = 1) (n : ℕ) :
    ‖x^n-1‖ ≤ n*‖x-1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (mul_unit_diff hx).trans (add_le_add le_rfl ih)

lemma correction_diff (hr : ∀ p ∈ P, ‖r p‖ = 1) (he : ∀ p ∈ P, ‖r p - 1‖ ≤ δ)
    (n : ℕ) : ‖correction P r n - 1‖ ≤ ∑ p ∈ P, (n.factorization p:ℝ)*δ := by
  induction P using Finset.induction_on with
  | empty => simp [correction]
  | @insert p P hp ih =>
    have hu := hr p (mem_insert_self ..)
    rw [sum_insert hp,correction,prod_insert hp]
    apply (mul_unit_diff (by rw [norm_pow,hu,one_pow])).trans
    exact add_le_add ((pow_unit_diff hu _).trans
      (mul_le_mul_of_nonneg_left (he _ (mem_insert_self ..)) (Nat.cast_nonneg _)))
      (ih (fun _ h => hr _ (mem_insert_of_mem h)) (fun _ h => he _ (mem_insert_of_mem h)))

theorem total_valuation (hp : p.Prime) (M : ℕ) :
    ∑ n ∈ Ioc 0 M, (n.factorization p:ℝ) ≤ M := by
  have hs : Ioc 0 M = Ico 1 (M+1) := by ext; simp; omega
  have h := (Nat.factorization_factorial_le_div_pred hp M).trans (Nat.div_le_self ..)
  rw [← Finset.prod_Ico_id_eq_factorial,
    Nat.factorization_prod_apply (fun n hn => Nat.ne_of_gt (mem_Ico.mp hn).1)] at h
  rw [hs]
  exact_mod_cast h

theorem tuned_total (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, ‖z p‖ = 1)
    (hd : 0 ≤ δ) (he : ∀ p ∈ P, ‖base t p - z p‖ ≤ δ) (M : ℕ) :
    ∑ n ∈ Ioc 0 M, ‖tuned P z t n - base t n‖ ≤ P.card * ((M:ℝ)*δ) := by
  let r := fun p => z p / base t p
  have hr (p) (h : p ∈ P) : ‖r p‖ = 1 := by simp [r,hz p h]
  have hv (p) (h : p ∈ P) : ‖r p - 1‖ ≤ δ := by
    have hn : base t p ≠ 0 := norm_ne_zero_iff.mp (by simp)
    rw [show r p = _ from rfl,div_sub_one hn,norm_div,norm_base,div_one,norm_sub_rev]
    exact he p h
  refine (sum_le_sum (s := Ioc 0 M) (g := fun n => ∑ p ∈ P, (n.factorization p:ℝ)*δ)
    (fun n _ => ?_)).trans ?_
  · change ‖base t n * correction P r n - base t n‖ ≤ _
    rw [show base t n * correction P r n - base t n = base t n * (correction P r n-1) by ring,
      norm_mul,norm_base,one_mul]
    exact correction_diff hr hv n
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => (M:ℝ)*δ) fun p hh => ?_).trans_eq (by simp)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (total_valuation (hp p hh) M) hd

end Chowla.Tuning
