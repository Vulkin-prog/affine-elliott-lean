module

public import AffineElliott.UnitChord
public import AffineElliott.SquareTail

/-! # A finite sign space realizing the rough part by completely multiplicative phases -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {n p W : ℕ} {Y y : ℝ} {f : ℕ → ℂ}

abbrev PrimeSigns (Y : ℝ) := ↥(primes Y) → Bool

def signedPrime (W : ℕ) (f : ℕ → ℂ) (σ : PrimeSigns Y) (p : ℕ) : ℂ :=
  if W < p then (if h : p ∈ primes Y then unitChord (f p) (σ ⟨p,h⟩) else 1) else 1

def signedPhase (W : ℕ) (f : ℕ → ℂ) (σ : PrimeSigns Y) :=
  fromPrimes (signedPrime W f σ)

theorem signed_phase (W : ℕ) (hf : MultiplicativeDisk f) (σ : PrimeSigns Y) :
    Phase (signedPhase W f σ) := by
  refine fromPrimes_phase fun p hp => ?_
  unfold signedPrime
  split_ifs <;> first | exact unitChord_norm (hf.2.1 _ hp.pos) _ | exact norm_one

theorem signed_prime (h : p ∈ primes Y) (W : ℕ) (f : ℕ → ℂ) (σ : PrimeSigns Y) :
    signedPhase W f σ p = if W < p then unitChord (f p) (σ ⟨p,h⟩) else 1 := by
  rw [signedPhase,fromPrimes_prime _ (mem_filter.mp h).2,signedPrime,dite_eq_left h]

theorem primes_cover (hy : y ≤ Y) (_hn : 0 < n) :
    (smooth y n).primeFactors ⊆ primes Y := by
  intro p hp
  have he := prime_power_pos hp
  rw [factor_smooth] at he
  have h : (p:ℝ) ≤ y := le_of_not_gt fun e => by simp [not_le.mpr e] at he
  exact (primes_mem ((Nat.cast_nonneg _).trans (h.trans hy))).mpr
    ⟨(Nat.mem_primeFactors.mp hp).1,h.trans hy⟩

theorem prod_cover (hs : n.primeFactors ⊆ primes Y) (f : ℕ → ℂ) :
    fromPrimes f n = ∏ p : ↥(primes Y), f p.val ^ n.factorization p.val := by
  rw [fromPrimes,Finsupp.prod,Nat.support_factorization,prod_coe_sort (primes Y)
    (fun p => f p ^ n.factorization p)]
  exact prod_subset hs fun p _ hp => by
    rw [show n.factorization p = 0 from
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]),pow_zero]

theorem signed_single (hn : 0 < n) (h : NoLargeSquare W n) (p : ↥(primes Y))
    (f : ℕ → ℂ) :
    finiteAvg (fun b => (if W < p.val then unitChord (f p.val) b else 1) ^ n.factorization p.val) =
      (highPrime W f p.val)^n.factorization p.val := by
  by_cases hw : W < p.val
  · have hp := h.pow_le hn (mem_filter.mp p.property).2 hw
    rcases Nat.eq_zero_or_pos (n.factorization p.val) with he|he
    · simp [he,finiteAvg_const]
    simp only [show n.factorization p.val = 1 by omega,hw,ite_true,pow_one,highPrime]
    exact unitChord_mean _
  simp [hw,highPrime,finiteAvg_const]

theorem signed_mean (hf : MultiplicativeDisk f) (hn : 0 < n)
    (hs : n.primeFactors ⊆ primes Y) (h : NoLargeSquare W n) :
    finiteAvg (fun σ : PrimeSigns Y => signedPhase W f σ n) = f (rough W n) := by
  let g := fun (p : ↥(primes Y)) (b : Bool) =>
    (if W < p.val then unitChord (f p.val) b else 1)^n.factorization p.val
  have he (σ : PrimeSigns Y) : signedPhase W f σ n = ∏ p, g p (σ p) := by
    rw [signedPhase,prod_cover hs]
    refine prod_congr rfl fun p _ => ?_
    simp only [g,signedPrime,dite_eq_left p.property]
  simp_rw [he]
  rw [finiteAvg_product g,← squareModel_exact hf hn h,squareModel,prod_cover hs]
  exact prod_congr rfl fun p _ => signed_single hn h p _

theorem high_smooth (hf : MultiplicativeDisk f) (hn : 0 < n) (hw : (W:ℝ) ≤ y) :
    f (smooth W n) * f (rough W (smooth y n)) = f (smooth y n) := by
  simpa only [smooth_smooth _ _ hn,min_eq_left hw] using
    split_input hf W (parts_pos y hn).1

theorem signed_low_mean (hf : MultiplicativeDisk f) (hn : 0 < n)
    (hw : (W:ℝ) ≤ y) (hy : y ≤ Y) (h : NoLargeSquare W n) :
    f (smooth W n) * finiteAvg (fun σ : PrimeSigns Y => signedPhase W f σ (smooth y n)) =
      f (smooth y n) := by
  rw [signed_mean hf (parts_pos y hn).1 (primes_cover hy hn) (h.dvd (smooth_dvd hn _)),
    high_smooth hf hn hw]

end
end AffineElliott
end
