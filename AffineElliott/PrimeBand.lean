module

public import AffineElliott.ResidueRoots
public import AffineElliott.GeneralArithmetic

/-! # One-digit comparison on an arbitrary band above the capped primes -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {n p W : ℕ} {z : ℝ} {f : ℕ → ℂ} {s : GeneralSite} {c : Candidate}

def primeBand (W : ℕ) (z : ℝ) := primes z \ primes W

theorem mem_primeBand (hz : (W:ℝ) ≤ z) :
    p ∈ primeBand W z ↔ p.Prime ∧ W < p ∧ (p:ℝ) ≤ z := by
  simp only [primeBand,Finset.mem_sdiff,primes_mem ((Nat.cast_nonneg W).trans hz),primes_mem (Nat.cast_nonneg W),
    Nat.cast_le]
  grind

theorem lowPart_product (hf : MultiplicativeDisk f) (hn : 0 < n) (hz : 0 ≤ z) :
    lowPart z f n = ∏ p ∈ primes z, f (p^n.factorization p) := by
  have hs : (smooth z n).primeFactors ⊆ primes z := by
    intro p hp
    have h := prime_power_pos hp
    rw [factor_smooth] at h
    exact (primes_mem hz).mpr ⟨(Nat.mem_primeFactors.mp hp).1,
      le_of_not_gt fun e => by simp [not_le.mpr e] at h⟩
  rw [lowPart,mult_prime_product hf (parts_pos z hn).1,prod_subset hs]
  · refine prod_congr rfl fun p hp => ?_
    rw [factor_smooth,ite_eq_left ((primes_mem hz).mp hp).2]
  intro p _ hp
  have he : (smooth z n).factorization p = 0 :=
    Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
  rw [he,pow_zero,hf.1]

def bandReading (W : ℕ) (z : ℝ) (f : ℕ → ℂ) (n : ℕ) :=
  ∏ p ∈ primeBand W z, digit p (f p) n

theorem digit_disk {u : ℂ} (hu : ‖u‖ ≤ 1) (p : ℕ) : Weight p (digit p u) := by
  refine ⟨fun n => by simp [digit], fun n => ?_⟩
  unfold digit
  split
  · exact hu
  exact norm_one.le

theorem bandReading_bound (hf : MultiplicativeDisk f) (W : ℕ) (z : ℝ) (n : ℕ) :
    ‖bandReading W z f n‖ ≤ 1 := by
  exact prod_unit_bound fun p hp => (digit_disk (hf.2.1 _
    ((mem_filter.mp (mem_sdiff.mp hp).1).2 : p.Prime).pos) p).2 n

theorem lowPart_band (hf : MultiplicativeDisk f) (hn : 0 < n) (hz : (W:ℝ) ≤ z)
    (hs : NoLargeSquare W n) :
    lowPart z f n = lowPart W f n * bandReading W z f n := by
  rw [lowPart_product hf hn ((Nat.cast_nonneg _).trans hz), lowPart_product hf hn (Nat.cast_nonneg _),
    ← prod_sdiff (primes_mono hz),mul_comm]
  refine congrArg (_ * ·) (prod_congr rfl fun p hp => ?_)
  obtain ⟨hp',hw,_⟩ := (mem_primeBand hz).mp hp
  have h := hs.pow_le hn hp' hw
  unfold digit
  split
  · rename_i hd
    have he := hp'.factorization_pos_of_dvd hn.ne' hd
    rw [show n.factorization p = 1 by omega,pow_one]
  · rename_i hd
    rw [Nat.factorization_eq_zero_of_not_dvd hd,pow_zero,hf.1]

theorem GeneralSite.finite_band (s : GeneralSite) (c : Candidate) (hn : 0 < n)
    (hz : (W:ℝ) ≤ z) (hs : NoLargeSquare W n) :
    s.finitePart c z n = s.finitePart c W n * bandReading W z (ratio s.f c.H) n := by
  rw [finitePart,finitePart,lowPart_band (s.mult.ratio c.phase) hn hz hs,mul_assoc]

theorem GeneralSite.band_error (s : GeneralSite) (c : Candidate) (hn : 0 < n)
    (hz : (W:ℝ) ≤ z) :
    ‖s.finitePart c z n - s.finitePart c W n * bandReading W z (ratio s.f c.H) n‖ ≤
      2 * squareLoss W n := by
  rw [squareLoss]
  split
  · rename_i h
    rw [s.finite_band c hn hz h,sub_self,norm_zero,mul_zero]
  · rw [mul_one]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    exact (add_le_add ((s.finite_disk _ _).2.1 n hn)
      ((mul_le_of_le_one_right (norm_nonneg _)
        (bandReading_bound (s.mult.ratio c.phase) _ _ _)).trans
          ((s.finite_disk _ _).2.1 n hn))).trans_eq (by norm_num)

theorem GeneralSite.factorial_stable (s : GeneralSite) (hq : c.q ≤ W) :
    StableAt W.factorial (s.finitePart c W) :=
  (s.finite_match c (Nat.cast_le.mpr hq)).stableAt
    (Nat.dvd_factorial c.pos hq) fun _ hp he => Nat.dvd_factorial hp.pos (Nat.cast_le.mp he)

/-- Joint capping and one-digit truncation. -/
theorem GeneralSite.band_total (s : GeneralSite) (hW : 0 < W)
    (hz : (W:ℝ) ≤ z) (hq : c.q ≤ W) (N J : ℕ) :
    (∑ n ∈ Ioc 0 N, ‖positivePart (s.finitePart c z) n -
      capWeight W.factorial J (s.finitePart c W) n * bandReading W z (ratio s.f c.H) n‖) ≤
      2*(N/W:ℝ) + 2*N/(2:ℝ)^J := by
  have he := (s.factorial_stable hq).loss (Nat.factorial_pos _) J N
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (squareLoss_total hW N)
    (by norm_num : (0:ℝ) ≤ 2)) he)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  have hn' := (mem_Ioc.mp hn).1
  simp only [positivePart, ite_eq_right hn'.ne']
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  refine add_le_add (s.band_error c hn' hz) ?_
  rw [← sub_mul,norm_mul,norm_sub_rev]
  exact mul_le_of_le_one_right (norm_nonneg _) (bandReading_bound (s.mult.ratio c.phase) _ _ _)

end
end AffineElliott
end
