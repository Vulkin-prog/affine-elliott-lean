module

public import AffineElliott.Nonstationary

/-! # A uniform comparison of short-period sums with cell integrals -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory intervalIntegral
variable {I : Finset ℕ} {X L U V : ℝ} {n P : ℕ} {φ f : ℝ → ℝ} {w : ℕ → ℂ}

def discrepancy (P : ℕ) (w : ℕ → ℂ) (n : ℕ) := ∑ i ∈ range n, (w i - cycle P w)

theorem discrepancy_next (P : ℕ) (w : ℕ → ℂ) (n : ℕ) :
    discrepancy P w (n+1) = discrepancy P w n + (w n - cycle P w) :=
  sum_range_succ _ _

theorem discrepancy_period (hP : 0 < P) (hw : Weight P w) :
    Function.Periodic (discrepancy P w) P := by
  intro n
  have e : (P:ℂ) * cycle P w = ∑ n ∈ range P, w n :=
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hP.ne')
  rw [discrepancy,sum_range_add,sum_sub_distrib (s:=range P),periodic_shift_sum hw.1,
    sum_const,card_range,nsmul_eq_mul,e,sub_self,add_zero]
  rfl

theorem discrepancy_bound (hP : 0 < P) (hw : Weight P w) (n : ℕ) :
    ‖discrepancy P w n‖ ≤ 2*P := by
  rw [← periodic_mod (discrepancy_period hP hw) n,discrepancy]
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ 2 (fun i _ => (norm_sub_le _ _).trans
    ((add_le_add (hw.2 _) (cycle_norm hP hw.2)).trans_eq (by norm_num)))).trans
  rw [card_range,nsmul_eq_mul,mul_comm]
  gcongr
  exact (Nat.mod_lt n hP).le

theorem telescopic_bound (hi : InScale X I) {A : ℕ → ℂ}
    (ha : ∀ n, ‖A n‖ ≤ U) (hu : 0 ≤ U) :
    ‖∑ n ∈ I, (A (n+1) - A n)‖ ≤ 2*U := by
  rcases I.eq_empty_or_nonempty with h|h
  · simp [h]; positivity
  obtain ⟨m,n,h,e⟩ := hi.endpoints h
  rw [e,sum_Ico_sub A h.le,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ha _) (ha _))

theorem periodic_discrete (hi : InScale X I) (hP : 0 < P) (hw : Weight P w)
    (hf : Differentiates I φ f) (hu : ∀ t, Cells I t → |f t| ≤ U) :
    ‖(∑ n ∈ I, w n * wave φ n) - cycle P w * ∑ n ∈ I, wave φ n‖ ≤
      4*P + I.card * (2*P*U) := by
  let A := fun n : ℕ => discrepancy P w n * wave φ n
  have ha (n) : ‖A n‖ ≤ 2*P := by
    unfold A
    rw [norm_mul,wave_norm,mul_one]
    exact discrepancy_bound hP hw _
  let B := fun n : ℕ => discrepancy P w (n+1) * (wave φ n - wave φ (n+1:ℕ))
  have hb (n) (hn : n ∈ I) : ‖B n‖ ≤ 2*P*U := by
    unfold B
    rw [norm_mul,norm_sub_rev,Nat.cast_succ]
    have he := hf.wave_bound hi hu (cell_left hn) (cell_right hn) (by simp)
    simp only [add_sub_cancel_left,mul_one] at he
    exact mul_le_mul (discrepancy_bound hP hw _) he (norm_nonneg _) (by positivity)
  have e : (∑ n ∈ I, w n * wave φ n) - cycle P w * (∑ n ∈ I, wave φ n) =
      (∑ n ∈ I, (A (n+1) - A n)) + ∑ n ∈ I, B n := by
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    unfold A B
    rw [discrepancy_next]
    ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add
    ((telescopic_bound hi ha (by positivity)).trans_eq (by ring))
    ((norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ hb).trans_eq (by rw [nsmul_eq_mul]))))

theorem cell_approx (hi : InScale X I) (hn : n ∈ I) (hf : Differentiates I φ f)
    (hu : ∀ t, Cells I t → |f t| ≤ U) :
    ‖wave φ n - ∫ t in (n:ℝ)..(n+1:ℝ), wave φ t‖ ≤ U := by
  have hw : ContinuousOn (wave φ) (Set.uIcc (n:ℝ) (n+1)) :=
    fun x hx => (hasDerivAt_wave (hf x (cell_span hn hx))).continuousAt.continuousWithinAt
  have he : (∫ _ in (n:ℝ)..(n+1:ℝ), wave φ n) = wave φ n := by simp
  rw [← he,← integral_sub intervalIntegrable_const hw.intervalIntegrable]
  have h : ∀ t ∈ Set.uIoc (n:ℝ) (n+1), ‖wave φ n - wave φ t‖ ≤ U := by
    rw [Set.uIoc_of_le (by simp)]
    intro t ht
    rw [norm_sub_rev]
    apply (hf.wave_bound hi hu (cell_left hn) ⟨n,hn,ht.1.le,ht.2⟩ ht.1.le).trans
    exact mul_le_of_le_one_right ((abs_nonneg _).trans (hu _ (cell_left hn))) (by linarith [ht.2])
  exact (norm_integral_le_of_norm_le_const h).trans_eq (by simp)

theorem periodic_approx (hi : InScale X I) (hP : 0 < P) (hw : Weight P w)
    (hf : Differentiates I φ f) (hu : ∀ t, Cells I t → |f t| ≤ U) :
    ‖(∑ n ∈ I, w n * wave φ n) - cycle P w * cellIntegral φ I‖ ≤
      4*P + I.card * ((2*P+1)*U) := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (cycle P w * ∑ n ∈ I, wave φ n) _).trans
  rw [← mul_sub,norm_mul,cellIntegral,← sum_sub_distrib]
  apply (add_le_add (periodic_discrete hi hP hw hf hu) (mul_le_of_le_one_left
    (norm_nonneg _) (cycle_norm hP hw.2))).trans
  exact (add_le_add le_rfl ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _
    (fun _ hn => cell_approx hi hn hf hu)))).trans_eq (by rw [nsmul_eq_mul]; ring)

theorem Jet.sum (hi : InScale X I) (hφ : Jet I φ 0 L U V) (hl : 0 < L)
    (hP : 0 < P) (hw : Weight P w) :
    ‖∑ n ∈ I, w n * wave φ n‖ ≤
      4*P + I.card * ((2*P+1)*U) + (2/L + I.card * (V/L^2)) := by
  have h := hφ.integral hi hl
  rw [Jet] at hφ
  obtain ⟨f,g,hf,_,he⟩ := hφ
  apply (norm_le_norm_sub_add _ (cycle P w * cellIntegral φ I)).trans
  rw [norm_mul]
  exact add_le_add (periodic_approx hi hP hw hf (fun t ht => (he t ht).2.2.1))
    ((mul_le_of_le_one_left (norm_nonneg _) (cycle_norm hP hw.2)).trans h)

end
end AffineElliott
end
