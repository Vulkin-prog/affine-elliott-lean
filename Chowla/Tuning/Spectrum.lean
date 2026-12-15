module

public import Chowla.Tuning.Isolate
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The spectrum of a product over a finite set of primes -/
@[expose] public noncomputable section
open Finset Real
namespace Chowla.Tuning
open PrimeTwist.Spectrum

variable {P : Finset ℕ}

/-- Multi-indices are encoded by integers using unique factorization. -/
def integer (v : ↥P → ℕ) := ∏ p : P, p.val ^ v p

lemma integer_pos (hp : ∀ p ∈ P, Nat.Prime p) (v : ↥P → ℕ) :
    0 < integer v :=
  prod_pos fun p _ => pow_pos (hp _ p.property).pos _

lemma integer_read (hp : ∀ p ∈ P, Nat.Prime p) (v : ↥P → ℕ) (q : P) :
    (integer v).factorization q = v q := by
  unfold integer
  rw [Nat.factorization_prod_apply (fun p _ => pow_ne_zero _ (hp _ p.property).ne_zero),
    sum_eq_single_of_mem q (mem_univ q)]
  · simp [(hp _ q.property).factorization_pow]
  intro p _ hn
  rw [(hp _ p.property).factorization_pow,Finsupp.single_eq_of_ne]
  exact fun he => hn (Subtype.ext he.symm)

def frequency (v : ↥P → ℕ) := Real.log (integer v)

theorem frequency_inj (hp : ∀ p ∈ P, Nat.Prime p) :
    Function.Injective (frequency (P := P)) := by
  intro v w h
  have hv : 0 < (integer v:ℝ) := by exact_mod_cast integer_pos hp v
  have hw : 0 < (integer w:ℝ) := by exact_mod_cast integer_pos hp w
  have e : integer v = integer w := by
    exact_mod_cast Real.log_injOn_pos hv hw h
  funext q
  rw [← integer_read hp v q, e, integer_read hp]

lemma frequency_eq (hp : ∀ p ∈ P, Nat.Prime p) (v : ↥P → ℕ) :
    frequency v = ∑ p : P, (v p:ℝ) * Real.log p.val := by
  rw [frequency,integer,Nat.cast_prod, Real.log_prod
    (fun p _ => Nat.cast_ne_zero.mpr (pow_ne_zero _ (hp _ p.property).ne_zero))]
  simp_rw [Nat.cast_pow, Real.log_pow]

lemma osc_pow (t x : ℝ) (n : ℕ) : osc t ((n:ℝ)*x) = osc t x ^ n := by
  induction n with
  | zero => simp [osc]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,osc_add,ih,pow_succ]

lemma osc_sum {ι : Type*} (s : Finset ι) (t : ℝ) (f : ι → ℝ) :
    osc t (∑ i ∈ s, f i) = ∏ i ∈ s, osc t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [osc]
  | @insert a s ha ih => rw [sum_insert ha, prod_insert ha, osc_add, ih]

def indices (P : Finset ℕ) (k : ℕ) : Finset (↥P → ℕ) :=
  Fintype.piFinset fun _ => range (k+1)

lemma indices_card (P : Finset ℕ) (k : ℕ) : (indices P k).card = (k+1)^P.card := by
  simp [indices,Fintype.card_piFinset]

def coeff (z : ℕ → ℂ) (k : ℕ) (v : ↥P → ℕ) : ℂ :=
  ∏ p : P, z p ^ (k-v p) * (k.choose (v p):ℂ)

def amplitude (P : Finset ℕ) (z : ℕ → ℂ) (k : ℕ) (t : ℝ) :=
  ∏ p : P, (osc t (Real.log p.val) + z p)^k

theorem expand (hp : ∀ p ∈ P, Nat.Prime p) (z : ℕ → ℂ) (k : ℕ) (t : ℝ) :
    amplitude P z k t = ∑ v ∈ indices P k, coeff z k v * osc t (frequency v) := by
  simp only [amplitude,add_pow,prod_univ_sum,indices]
  apply sum_congr rfl
  intro v _
  rw [frequency_eq hp, osc_sum, coeff,← prod_mul_distrib]
  exact prod_congr rfl fun p _ => by rw [osc_pow]; ring

lemma coeff_mass (hp : ∀ p ∈ P, Nat.Prime p) (z : ℕ → ℂ) (hz : ∀ p ∈ P, ‖z p‖ = 1)
    (k : ℕ) : ((2:ℝ)^k)^P.card ≤ ∑ v ∈ indices P k, ‖coeff z k v‖ := by
  have h := norm_sum_le (indices P k) (fun v => coeff (fun _ => 1) k v * osc 0 (frequency v))
  rw [← expand hp (fun _ => 1)] at h
  have he : ‖amplitude P (fun _ => 1) k 0‖ = ((2:ℝ)^k)^P.card := by
    simp [amplitude,osc,one_add_one_eq_two]
  rw [he] at h
  refine h.trans_eq (sum_congr rfl fun v _ => ?_)
  rw [norm_mul,norm_osc,mul_one,coeff,coeff,norm_prod,norm_prod]
  exact prod_congr rfl fun p _ => by simp only [norm_mul,norm_pow,hz _ p.property,norm_one]

end Chowla.Tuning
