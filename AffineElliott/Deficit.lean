module

public import AffineElliott.SignDistance
public import AffineElliott.Missing

/-! # Using a completely multiplicative majorant to control the defect -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {n W N : ℕ} {y δ X : ℝ} {f B : ℕ → ℂ}

def absoluteModel (W : ℕ) (f : ℕ → ℂ) (y : ℝ) (n : ℕ) : ℂ :=
  ‖squareModel W f (smooth y n)‖

theorem absolute_complete (W : ℕ) (hf : MultiplicativeDisk f) (y : ℝ) :
    CompleteDisk (absoluteModel W f y) := by
  have h := squareModel_complete W hf
  refine ⟨by simp [absoluteModel,smooth_one,h.1],fun n hn => ?_,fun n m hn hm => ?_⟩
  · rw [absoluteModel,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact h.2.1 _ (parts_pos _ hn).1
  · rw [absoluteModel,absoluteModel,absoluteModel,smooth_mul y hn hm,
      h.2.2 _ _ (parts_pos _ hn).1 (parts_pos _ hm).1,norm_mul,Complex.ofReal_mul]

theorem deficit_distance (hf : MultiplicativeDisk f) (W : ℕ) (y t : ℝ) :
    deficit f y ≤ distSq (absoluteModel W f y) (arch t) y + lowLoss W := by
  rw [deficit,distSq]
  refine omit_low (fun p _ => by linarith [norm_nonneg (f p)]) (fun p hp => ?_) ?_
  · have h := (mem_filter.mp hp).2.pos
    exact sub_nonneg.mpr ((abs_le.mp (disk_inner ((absolute_complete W hf y).2.1 _ h)
      ((arch_phase t).1.2.1 _ h))).2)
  intro p hp he
  have pr := (mem_filter.mp hp).2
  have hm : (p:ℝ) ≤ y := by
    rcases le_total 0 y with h|h
    · exact ((primes_mem h).mp hp).2
    obtain ⟨g,_⟩ := mem_filter.mp hp
    rw [Nat.floor_of_nonpos h,mem_range] at g
    exact (not_lt_of_ge pr.one_le g).elim
  rw [absoluteModel,smooth_of_le pr.pos hm,squareModel,fromPrimes_prime _ pr,highPrime,ite_eq_left he]
  refine sub_le_sub_left ((Complex.re_le_norm _).trans ?_) _
  rw [norm_mul,Complex.norm_conj,(arch_phase t).2 _ pr.pos,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]

theorem marked_domination (hf : MultiplicativeDisk f) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (hw : (W:ℝ) ≤ y) (hn : 0 < n) :
    ‖marked y f B n‖ ≤ (absoluteModel W f y n).re + squareLoss W n := by
  rw [absoluteModel,Complex.ofReal_re,squareLoss]
  split
  next hs =>
    rw [squareModel_exact hf (parts_pos y hn).1 (hs.dvd (smooth_dvd hn y)),
      add_zero,marked,positivePart,ite_eq_right hn.ne',norm_mul,← high_smooth hf hn hw,norm_mul]
    apply le_trans (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hB _ (parts_pos y hn).2))
    exact mul_le_of_le_one_left (norm_nonneg _) (hf.2.1 _ (parts_pos W hn).1)
  exact (marked_bound hf.2.1 hB y n).trans (le_add_of_nonneg_left (norm_nonneg _))

theorem marked_dominating_total (hW : 0 < W) (hf : MultiplicativeDisk f)
    (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1) (hw : (W:ℝ) ≤ y) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖marked y f B n‖ ≤
      ‖∑ n ∈ Ioc 0 N, absoluteModel W f y n‖ + N/(W:ℝ) := by
  apply (sum_le_sum fun n hn => marked_domination hf hB hw (mem_Ioc.mp hn).1).trans
  rw [sum_add_distrib,← Complex.re_sum]
  exact add_le_add (Complex.re_le_norm _) (squareLoss_total hW N)

theorem deficit_prefix (hδ : 0 < δ) (hW : 0 < W) (he : 1/(W:ℝ) ≤ δ/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ N : ℕ, X ≤ N →
    ∀ y : ℝ, (W:ℝ) ≤ y → y ≤ X → ∀ f B : ℕ → ℂ, MultiplicativeDisk f →
    (∀ n, 0 < n → ‖B n‖ ≤ 1) →
    δ*N ≤ ∑ n ∈ Ioc 0 N, ‖marked y f B n‖ → deficit f y ≤ C := by
  obtain ⟨U,hU,hu,hs⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_gt_atTop (2/δ)).and large_smooth_inverse)).exists
  have hu' := zero_lt_one.trans_le hU
  have hh : 1/U^2 < δ/2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left (le_self_pow₀ hU (by decide : 2 ≠ 0)) hδ.le,
      (div_lt_iff₀ hδ).mp hu]
  refine ⟨4*log U + lowLoss W,add_nonneg (by have := log_nonneg hU; positivity)
    (lowLoss_nonneg W),?_⟩
  filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually_ge_atTop (U^6)]
    with X hx hl N hn y hw hy f B hf hB hm
  have hp := hx.trans_le hn
  have h₁ := hm.trans (marked_dominating_total hW hf hB hw N)
  have h₂ : (N:ℝ)/U^2 < ‖∑ n ∈ Ioc 0 N, absoluteModel W f y n‖ := by
    have hg := mul_lt_mul_of_pos_right hh hp
    have hb := mul_le_mul_of_nonneg_right he hp.le
    rw [div_mul_eq_mul_div,one_mul] at hg hb
    linarith
  obtain ⟨t,_,ht⟩ := hs N (hl.trans (log_le_log hx hn)) _ (absolute_complete W hf y) h₂
  refine (deficit_distance hf W y t).trans (add_le_add ?_ le_rfl)
  apply le_trans _ ht.le
  exact sum_le_sum_of_subset_of_nonneg (primes_mono (hy.trans hn)) fun p h _ =>
    charge_nonneg (absolute_complete W hf y) (arch_phase t).1 (mem_filter.mp h).2

end
end AffineElliott
end
