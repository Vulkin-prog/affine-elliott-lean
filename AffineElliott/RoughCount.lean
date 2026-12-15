module

public import AffineElliott.Hyperbola
public import AffineElliott.Halasz

/-! # A rough count from the cofactor injection and Chebyshev -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ArithmeticFunction (vonMangoldt vonMangoldt_sum vonMangoldt_nonneg)

variable {N : ℕ} {y : ℝ}

/-- A cofactor divisor of a rough number is still rough. -/
theorem large_div {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (h : smooth y n = 1) :
    smooth y (n/d) = 1 := by
  have hd' := Nat.pos_of_dvd_of_pos hd hn
  apply ((smooth_mul_eq_one hd' (Nat.div_pos (Nat.le_of_dvd hn hd) hd')).mp _).2
  rwa [Nat.mul_div_cancel' hd]

theorem sum_log_large_le (y : ℝ) (N : ℕ) :
    ∑ d ∈ largeParts y N, log d ≤ (log 4 + 4) * N * ∑ d ∈ largeParts y N, 1 / (d:ℝ) := by
  let F (d u : ℕ) := if smooth y d = 1 then vonMangoldt u else 0
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, F d (n/d) := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (show largeParts y N ⊆ Ioc 0 N from filter_subset _ _) (fun n _ _ =>
          sum_nonneg (fun d _ => by unfold F; split; exact vonMangoldt_nonneg; exact le_rfl)))
      refine sum_le_sum fun n hn => le_of_eq ?_
      rw [← vonMangoldt_sum,← Nat.sum_div_divisors]
      refine sum_congr rfl fun d hd => ?_
      have h : smooth y d = 1 := by
        have e := large_div (mem_large.mp hn).1.1 (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
          (mem_large.mp hn).2
        rwa [Nat.div_div_self (Nat.mem_divisors.mp hd).1 (mem_large.mp hn).1.1.ne'] at e
      simp [F,h]
    _ = ∑ d ∈ largeParts y N, ∑ u ∈ Ioc 0 (N/d), vonMangoldt u := by
      rw [hyperbola,largeParts,sum_filter]
      refine sum_congr rfl fun d _ => ?_
      by_cases h : smooth y d = 1 <;> simp [F,h]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      have hd₀ := (mem_large.mp hd).1.1
      have h := Chebyshev.psi_le_const_mul_self (show 0 ≤ (N:ℝ)/d by positivity)
      rw [Chebyshev.psi,Nat.floor_div_natCast,Nat.floor_natCast] at h
      exact h.trans_eq (by ring)

theorem rough_count_aux (hN : 0 < N) (y : ℝ) :
    ((largeParts y N).card:ℝ) * log N ≤
      ∑ d ∈ largeParts y N, log d + 2 * N := by
  have h := Erdos970.Mertens.sum_log_ge (show 1 ≤ (N:ℝ) by exact_mod_cast hN)
  rw [Nat.floor_natCast] at h
  have he : ∑ d ∈ largeParts y N, (log N-log d) ≤ ∑ d ∈ Ioc 0 N, (log N-log d) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d hd _ =>
      sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr (mem_Ioc.mp hd).1)
        (Nat.cast_le.mpr (mem_Ioc.mp hd).2))
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,tsub_zero] at he
  linarith

def roughTail (y : ℝ) (N : ℕ) := (largeParts y N).erase 1

theorem mem_roughTail {d : ℕ} :
    d ∈ roughTail y N ↔ 1 < d ∧ d ≤ N ∧ smooth y d = 1 := by
  rw [roughTail,mem_erase,mem_large]
  omega

/-- Uniform in the cutoff, including when there is no nontrivial cofactor. -/
theorem rough_count (hy : 1 ≤ y) (hl : 1 ≤ log y) (N : ℕ) :
    ((roughTail y N).card:ℝ) ≤ (32 / log y) * N := by
  have hy0 := zero_lt_one.trans_le hy
  have hl0 := zero_lt_one.trans_le hl
  by_cases he : y ≤ N
  · have hn := hy.trans he
    have hN := rough_count_aux (show 0 < N by exact_mod_cast hn) y
    have h := large_harmonic hy he hl
    have e := sum_log_large_le y N
    have g : log 4 + 4 ≤ 9 := by linarith [log_le_self (by norm_num : (0:ℝ) ≤ 4)]
    have ho : (0:ℝ) ≤ log 4 + 4 := by positivity
    have hp := log_le_log hy0 he
    have hx := zero_lt_one.trans_le (hl.trans hp)
    have hcard : ((roughTail y N).card:ℝ) ≤ (largeParts y N).card :=
      Nat.cast_le.mpr (card_le_card (erase_subset _ _))
    apply hcard.trans
    rw [div_mul_eq_mul_div,le_div_iff₀ hl0]
    apply le_of_mul_le_mul_right _ hx
    have he' := mul_le_mul_of_nonneg_left h (mul_nonneg ho (Nat.cast_nonneg N))
    have he'' := mul_le_mul_of_nonneg_right g (mul_nonneg (Nat.cast_nonneg N) hx.le)
    have hs := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg N)
    linarith only [mul_le_mul_of_nonneg_right (hN.trans (add_le_add_left e _)) hl0.le,
      he',he'',hs,mul_pos (Nat.cast_pos.mpr (show 0 < N by exact_mod_cast hn)) hx]
  · have h : roughTail y N = ∅ := by
      apply eq_empty_of_forall_notMem
      intro d hd
      obtain ⟨h,k,l⟩ := mem_roughTail.mp hd
      rw [smooth_of_le (by omega) ((Nat.cast_le.mpr k).trans (le_of_not_ge he))] at l
      omega
    rw [h,card_empty,Nat.cast_zero]
    positivity

end
end AffineElliott
end
