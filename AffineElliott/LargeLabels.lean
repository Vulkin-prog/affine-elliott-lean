module

public import AffineElliott.SmoothTail
public import AffineElliott.CapTail
public import AffineElliott.Cells

/-! # Most pairs of rough labels are large and determine the argument -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {I : Finset ℕ} {X y : ℝ} {a d n m : ℕ}

def labelPair (y : ℝ) (n : ℕ) := (rough y n,rough y (n+1))

def labelCut (X : ℝ) := X^((9:ℝ)/10)

def retainedLabels (X y : ℝ) (I : Finset ℕ) :=
  I.filter fun n => labelCut X < (rough y n:ℝ) ∧ labelCut X < (rough y (n+1):ℝ)

theorem rough_dvd (y : ℝ) (hn : 0 < n) : rough y n ∣ n :=
  dvd_of_mul_left_eq _ (parts_mul y hn)

theorem label_size (hX : 0 < X) : labelCut X ^ 2 = X * X^((4:ℝ)/5) := by
  rw [labelCut,pow_two,← rpow_add hX,show (9:ℝ)/10+9/10=1+4/5 by norm_num,
    rpow_add hX,rpow_one]

theorem neighbor_range (hx : 1 ≤ X) (hi : InScale X I) (hn : n ∈ I)
    (ha : a ≤ 1) : n+a ∈ Ioc 0 ⌊3*X⌋₊ := by
  obtain ⟨hl,hu⟩ := hi.2 _ hn
  have hp : 1 ≤ n := by exact_mod_cast hx.trans hl
  refine mem_Ioc.mpr ⟨by omega,Nat.le_floor ?_⟩
  have ha' : (a:ℝ) ≤ 1 := by exact_mod_cast ha
  rw [Nat.cast_add]
  linarith

theorem label_fibre (hx : 1 ≤ X) (hi : InScale X I) (ha : a ≤ 1)
    (hd : labelCut X < (d:ℝ)) :
    ((I.filter fun m => rough y (m+a) = d).card:ℝ) ≤ 3*X/labelCut X := by
  have hx' := zero_lt_one.trans_le hx
  have hl : 0 < labelCut X := rpow_pos_of_pos hx' _
  have hd' := Nat.cast_pos.mp (hl.trans hd)
  have h : (I.filter fun m => rough y (m+a) = d).card ≤
      ((Ioc 0 ⌊3*X⌋₊).filter fun m => d ∣ m).card := by
    refine card_le_card_of_injOn (fun m => m+a) ?_ (fun _ _ _ _ h => Nat.add_right_cancel h)
    intro m hm
    obtain ⟨hm,he⟩ := mem_filter.mp hm
    have h₁ := neighbor_range hx hi hm ha
    exact mem_filter.mpr ⟨h₁,he ▸ rough_dvd y (mem_Ioc.mp h₁).1⟩
  apply (Nat.cast_le.mpr (h.trans (multiples_card _ hd'))).trans
  exact (nat_div_cast_le _ _).trans (div_le_div₀ (by positivity) (Nat.floor_le (by positivity)) hl hd.le)

theorem lost_cost (hx : 1 ≤ X) (hi : InScale X I) (ha : a ≤ 1) (hy : 1 ≤ y) :
    ∑ n ∈ I, log (smooth y (n+a)) ≤ 12*X*log y := by
  have h : ∑ n ∈ I, log (smooth y (n+a)) ≤ ∑ n ∈ Ioc 0 ⌊3*X⌋₊, log (smooth y n) := by
    exact sum_le_sum_of_injOn (fun n => n+a)
      (fun _ _ _ _ he => Nat.add_right_cancel he)
      (image_subset_iff.mpr fun n hn => neighbor_range hx hi hn ha) (fun _ _ => le_rfl)
      (fun n hn _ => log_nonneg (by exact_mod_cast (parts_pos y (mem_Ioc.mp hn).1).1))
  refine (h.trans (smooth_log_total hy _)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (log_nonneg hy)
  linarith [Nat.floor_le (by positivity : 0 ≤ 3*X)]

theorem small_label (hx : 1 ≤ X) (hn : X ≤ (n:ℝ)) (h : (rough y n:ℝ) ≤ labelCut X) :
    log X / 10 ≤ log (smooth y n) := by
  have hx' := zero_lt_one.trans_le hx
  have hn' := Nat.cast_pos.mp (hx'.trans_le hn)
  obtain ⟨hp,hq⟩ := parts_pos y hn'
  have h₁ := log_le_log (Nat.cast_pos.mpr hq) h
  rw [labelCut,log_rpow hx'] at h₁
  have h₂ := log_le_log hx' hn
  have h₃ := log_mul (Nat.cast_pos (α:=ℝ) |>.mpr hp).ne' (Nat.cast_pos (α:=ℝ) |>.mpr hq).ne'
  rw [← Nat.cast_mul,parts_mul _ hn'] at h₃
  linarith

theorem lost_labels (hx : 1 < X) (hi : InScale X I) (hy : 1 ≤ y) :
    (I.card:ℝ) - (retainedLabels X y I).card ≤ 240*X*log y/log X := by
  have hl := log_pos hx
  let J := I \ retainedLabels X y I
  have he : (J.card:ℝ) = (I.card:ℝ) - (retainedLabels X y I).card := by
    have hs : retainedLabels X y I ⊆ I := filter_subset _ _
    rw [show J = I \ retainedLabels X y I by rfl,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
  let c (n : ℕ) := log (smooth y n) + log (smooth y (n+1))
  have h₀ (n : ℕ) (hn : n ∈ I) : 0 ≤ log (smooth y n) ∧ 0 ≤ log (smooth y (n+1)) := by
    have hn' := Nat.cast_pos.mp ((zero_lt_one.trans hx).trans_le (hi.2 n hn).1)
    exact ⟨log_nonneg (by exact_mod_cast (parts_pos y hn').1),
      log_nonneg (by exact_mod_cast (parts_pos y (Nat.succ_pos n)).1)⟩
  have h₁ : ∑ _ ∈ J, log X/10 ≤ ∑ n ∈ I, c n := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show J ⊆ I from sdiff_subset)
      (fun n hn _ => add_nonneg (h₀ n hn).1 (h₀ n hn).2))
    apply sum_le_sum
    intro n hn
    obtain ⟨hn,he⟩ := mem_sdiff.mp hn
    have hg := (hi.2 _ hn).1
    have he' := mt (fun h => mem_filter.mpr ⟨hn,h⟩) he
    by_cases hh : (rough y n:ℝ) ≤ labelCut X
    · exact (small_label hx.le hg hh).trans (le_add_of_nonneg_right (h₀ n hn).2)
    have hh' : (rough y (n+1):ℝ) ≤ labelCut X := le_of_not_gt fun e => he' ⟨lt_of_not_ge hh,e⟩
    exact (small_label hx.le (hg.trans (by simp)) hh').trans (le_add_of_nonneg_left (h₀ n hn).1)
  rw [sum_const,nsmul_eq_mul,he] at h₁
  have h₂ : ∑ n ∈ I, c n ≤ 24*X*log y := by
    simpa only [c,sum_add_distrib,Nat.add_zero] using
      (add_le_add (lost_cost hx.le hi (a:=0) (by decide) hy) (lost_cost hx.le hi le_rfl hy)).trans_eq
        (show 12*X*log y + 12*X*log y = 24*X*log y by ring)
  rw [le_div_iff₀ hl]
  linarith only [h₁,h₂]

end
end AffineElliott
end
