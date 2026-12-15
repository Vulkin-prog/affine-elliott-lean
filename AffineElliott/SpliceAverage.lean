module

public import AffineElliott.GeneralModel

/-! # Uniform expectation of a product of the scalar and the small-prime model -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable (s : GeneralSite) {X z : ℝ} {H : ℕ → ℂ} {W n d : ℕ}

theorem GeneralSite.splice_average (hw : (W:ℝ) ≤ z) (hz : z ≤ s.cutoff) (hy : s.cutoff ≤ X)
    (hn : 0 < n) (hd : 0 < d) (h : NoLargeSquare W n) (h' : NoLargeSquare W d)
    (H : ℕ → ℂ) :
    s.f (smooth W n) * finiteAvg (fun σ : PrimeSigns X =>
      (s.realize W σ).general.spliced z H n d) = s.spliced z H n d := by
  have e := s.average (splice_pos z hn hd) (h.splice h' _ hn hd) (hw.trans hz) hy
  rw [smooth_splice_low hw hn hd] at e
  simp only [spliced,finiteAvg_mul,← mul_assoc]
  exact congrArg (· * spliceTwist z H n d) e

theorem GeneralSite.splice_error (hw : (W:ℝ) ≤ z) (hz : z ≤ s.cutoff) (hy : s.cutoff ≤ X)
    (hn : 0 < n) (hd : 0 < d) (hH : Phase H) :
    ‖s.spliced z H n d - smallCap W s.f n * finiteAvg (fun σ : PrimeSigns X =>
      (s.realize W σ).general.spliced z H n d)‖ ≤
      (‖s.f (smooth W n) - smallCap W s.f n‖ + 2 * squareLoss W n) + 2 * squareLoss W d := by
  let A := finiteAvg fun σ : PrimeSigns X => (s.realize W σ).general.spliced z H n d
  have hA : ‖A‖ ≤ 1 := finiteAvg_bound fun σ =>
    (s.realize W σ).general.spliced_bound z hH hn hd
  by_cases h : NoLargeSquare W n ∧ NoLargeSquare W d
  · rw [← s.splice_average hw hz hy hn hd h.1 h.2 H,← sub_mul,norm_mul]
    simp only [squareLoss,h.1,h.2,ite_true,mul_zero,add_zero]
    exact mul_le_of_le_one_right (norm_nonneg _) hA
  have he : 1 ≤ squareLoss W n + squareLoss W d := by
    unfold squareLoss
    split_ifs <;> norm_num
    tauto
  have hg : ‖smallCap W s.f n * A‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hA).trans ((smallCap_weight W s.mult).2 _)
  apply (norm_sub_le _ _).trans
  change ‖s.spliced z H n d‖ + ‖smallCap W s.f n * A‖ ≤ _
  linarith [s.spliced_bound z hH hn hd,norm_nonneg (s.f (smooth W n)-smallCap W s.f n)]

theorem GeneralSite.approx_error (hW : 0 < W) (hx : 0 < X)
    (hw : (W:ℝ) ≤ z) (hz : z ≤ s.cutoff) (hy : s.cutoff ≤ X) (hn : 0 < n) (hH : Phase H) :
    ‖s.approx X z H n - withCap W s.f (fun σ : PrimeSigns X =>
      (s.realize W σ).approx X z H) n‖ ≤
      (‖s.f (smooth W n) - smallCap W s.f n‖ + 2 * squareLoss W n) + 2 / (W:ℝ) := by
  have he (σ : PrimeSigns X) : (s.realize W σ).approx X z H n =
      (∑ d ∈ Ioc 0 ⌊X⌋₊, (s.realize W σ).general.spliced z H n d) / X :=
    (s.realize W σ).general.approx_splice X hz hH hn
  rw [s.approx_splice X hz hH hn,withCap]
  simp_rw [he]
  rw [finiteAvg_div,finiteAvg_sum,← mul_div_assoc,mul_sum,← sub_div,← sum_sub_distrib,
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,div_le_iff₀ hx]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun d hd => s.splice_error hw hz hy hn (mem_Ioc.mp hd).1 hH).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul, Nat.card_Ioc,Nat.sub_zero,← mul_sum,add_mul]
  have hf := Nat.floor_le hx.le
  refine add_le_add ?_ ?_
  · rw [mul_comm _ X]
    exact mul_le_mul_of_nonneg_right hf (add_nonneg (norm_nonneg _)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (squareLoss_nonneg W n)))
  exact (mul_le_mul_of_nonneg_left ((squareLoss_total hW ⌊X⌋₊).trans
    (div_le_div_of_nonneg_right hf (Nat.cast_nonneg W))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

theorem GeneralSite.approx_total (hW : 0 < W) (hx : 0 < X)
    (hw : (W:ℝ) ≤ z) (hz : z ≤ s.cutoff) (hy : s.cutoff ≤ X) (hH : Phase H) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖s.approx X z H n - withCap W s.f (fun σ : PrimeSigns X =>
      (s.realize W σ).approx X z H) n‖ ≤ 6 * N / (W:ℝ) := by
  apply (sum_le_sum fun n hn => s.approx_error hW hx hw hz hy (mem_Ioc.mp hn).1 hH).trans
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,
    ← mul_sum]
  exact (add_le_add (add_le_add (smallCap_total s.mult hW N)
    (mul_le_mul_of_nonneg_left (squareLoss_total hW N) (by norm_num : (0:ℝ) ≤ 2)))
    le_rfl).trans_eq (by ring)

end
end AffineElliott
end
