module

public import AffineElliott.SignedLaw

/-! # Mean ℓ¹ control on dropping small factors and changing normalizations -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {X C : ℝ} {n : ℕ}

def listCut (X : ℝ) := exp (√(log X))

theorem listCut_lower (X : ℝ) : 1 ≤ listCut X := one_le_exp (sqrt_nonneg _)

theorem listCut_upper (hX : 1 < X) (hl : 1 ≤ log X) : listCut X ≤ X := by
  rw [listCut, ← le_log_iff_exp_le (zero_lt_one.trans hX), sqrt_le_iff]
  exact ⟨by linarith,by nlinarith⟩

theorem listCut_tendsto : Tendsto listCut atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_sqrt_atTop.comp tendsto_log_atTop)

def reducedProfile (X : ℝ) (n : ℕ) := primeProfile X (rough (listCut X) n)

theorem drop_total (hX : 1 < X) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, dist (primeProfile X n) (reducedProfile X n) ≤
      4*N / √(log X) := by
  have hx := log_pos hX
  have e (n : ℕ) (hn : n ∈ Ioc 0 N) :
      dist (primeProfile X n) (reducedProfile X n) =
        log (smooth (listCut X) n) / log X :=
    primeProfile_delete hX.le _ (mem_Ioc.mp hn).1
  rw [sum_congr rfl e, ← sum_div]
  apply (div_le_div_of_nonneg_right (smooth_log_total (listCut_lower X) N) hx.le).trans_eq
  rw [listCut, log_exp, div_eq_div_iff hx.ne' (sqrt_pos_of_pos hx).ne', mul_assoc,
    mul_self_sqrt hx.le]

theorem common_total (hX : 1 < X) (hC : 1 ≤ C) :
    ∑ n ∈ Ioc 0 ⌊C*X⌋₊, dist (primeList n) (primeProfile X n) ≤
      C*X*(2+log C) / log X := by
  have hx := log_pos hX
  have hc := log_nonneg hC
  have hc' := zero_lt_one.trans_le hC
  have hx' := zero_lt_one.trans hX
  have h : 1 ≤ C*X := one_le_mul_of_one_le_of_one_le hC hX.le
  have hlo := log_nonneg h
  have hl := Nat.floor_le (zero_le_one.trans h)
  have hs := Erdos970.Mertens.sum_log_ge h
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊C*X⌋₊, (log (C*X) - log n + log C) / log X := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn,hn'⟩ := mem_Ioc.mp hn
      have he := log_le_log (Nat.cast_pos.mpr hn) ((Nat.cast_le.mpr hn').trans hl)
      rcases Nat.eq_or_lt_of_le (show 1 ≤ n from hn) with rfl|hn
      · rw [primeList, primeProfile_one, primeProfile_one, dist_self]
        exact div_nonneg (add_nonneg (sub_nonneg.mpr he) hc) hx.le
      rw [dist_comm, primeList_change hn, show log n/log X - 1 = (log n - log X)/log X by rw [sub_div, div_self hx.ne']]
      rw [abs_div, abs_of_pos hx]
      apply div_le_div_of_nonneg_right _ hx.le
      rw [log_mul hc'.ne' hx'.ne'] at he ⊢
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    _ ≤ _ := by
      rw [← sum_div, sum_add_distrib, sum_sub_distrib, sum_const, sum_const, Nat.card_Ioc,
        tsub_zero, nsmul_eq_mul, nsmul_eq_mul]
      apply div_le_div_of_nonneg_right _ hx.le
      linarith [mul_le_mul_of_nonneg_right hl hlo, mul_le_mul_of_nonneg_right hl hc]

theorem list_truncation (hX : 1 < X) (hC : 1 ≤ C) (hl : 1 ≤ log X) :
    ∑ n ∈ Ioc 0 ⌊C*X⌋₊, dist (primeList n) (reducedProfile X n) ≤
      C*X*(6+log C) / √(log X) := by
  have hc' := zero_lt_one.trans_le hC
  have hx' := zero_lt_one.trans hX
  have hx := log_pos hX
  have hc := log_nonneg hC
  have h := Nat.floor_le (show 0 ≤ C*X by positivity)
  have hs : √(log X) ≤ log X := sqrt_le_iff.mpr ⟨hx.le,by nlinarith⟩
  apply (sum_le_sum (fun n _ => dist_triangle (primeList n) (primeProfile X n)
    (reducedProfile X n))).trans
  rw [sum_add_distrib]
  apply (add_le_add (common_total hX hC) (drop_total hX _)).trans
  apply (add_le_add
    (div_le_div_of_nonneg_left (show 0 ≤ C*X*(2+log C) by positivity) (sqrt_pos_of_pos hx) hs)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 4 by norm_num))
      (sqrt_nonneg (log X)))).trans_eq
  ring

end
end AffineElliott
end
