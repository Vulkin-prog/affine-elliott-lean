module

public import AffineElliott.PrimeIntegral

/-! # Rounding both endpoints and allowing every choice of open or closed interval -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- Integer points in a real interval of either endpoint convention.
An interval consisting of one point and an empty interval are both allowed. -/
def IntervalPoints (a b : ℝ) (S : Finset ℕ) :=
  (∀ n ∈ S, a ≤ (n:ℝ) ∧ (n:ℝ) ≤ b) ∧
    ∀ n : ℕ, a < n → (n:ℝ) < b → n ∈ S

theorem norm_single_cut (c : ℕ → ℂ) (hc : ∀ n : ℕ, n.Prime → ‖c n‖ ≤ 1)
    {S T : Finset ℕ} (h : #(S \ T) ≤ 1) :
    ‖(∑ n ∈ S with n.Prime, c n) - ∑ n ∈ S ∩ T with n.Prime, c n‖ ≤ 1 := by
  rw [sum_filter,sum_filter,← sum_sdiff_eq_sub (inter_subset_left),sdiff_inter_self_left]
  refine le_trans (b := ∑ _n ∈ S \ T, (1:ℝ)) (norm_sum_le_of_le _ ?_) ?_
  · intro n _
    split
    · exact hc n ‹_›
    · simp
  · simpa using (show ((#(S \ T)):ℝ) ≤ 1 by exact_mod_cast h)

theorem prime_end_change (c : ℕ → ℂ) (hc : ∀ n : ℕ, n.Prime → ‖c n‖ ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {S : Finset ℕ} (hS : IntervalPoints a b S) :
    ‖(∑ n ∈ S with n.Prime, c n) -
      ∑ n ∈ Icc (⌊a⌋₊+1) ⌊b⌋₊ with n.Prime, c n‖ ≤ 2 := by
  let T := Icc (⌊a⌋₊+1) ⌊b⌋₊
  have hl : ∀ n ∈ S \ T, (n:ℝ) = a := by
    intro n hn
    obtain ⟨hm,ht⟩ := mem_sdiff.mp hn
    obtain ⟨hnl,hnr⟩ := hS.1 n hm
    exact le_antisymm (le_of_not_gt (fun h =>
      ht (mem_Icc.mpr ⟨(Nat.floor_lt ha).mpr h,Nat.le_floor hnr⟩))) hnl
  have hr : ∀ n ∈ T \ S, (n:ℝ) = b := by
    intro n hn
    obtain ⟨ht,hm⟩ := mem_sdiff.mp hn
    obtain ⟨hnl,hnr⟩ := mem_Icc.mp ht
    exact le_antisymm ((show (n:ℝ) ≤ ⌊b⌋₊ by exact_mod_cast hnr).trans
      (Nat.floor_le (ha.trans hab))) (le_of_not_gt (fun h =>
      hm (hS.2 n ((Nat.floor_lt ha).mp hnl) h)))
  have h₁ := norm_single_cut c hc (S:=S) (T:=T)
    (card_le_one.mpr fun i hi j hj => Nat.cast_injective (R:=ℝ) ((hl i hi).trans (hl j hj).symm))
  have h₂ := norm_single_cut c hc (S:=T) (T:=S)
    (card_le_one.mpr fun i hi j hj => Nat.cast_injective (R:=ℝ) ((hr i hi).trans (hr j hj).symm))
  rw [inter_comm T S,norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ h₂).trans (by norm_num))

theorem prime_end_integral (t : ℝ) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ‖(∫ v in (⌊a⌋₊:ℝ)..(⌊b⌋₊:ℝ), primeDensity t v) -
      ∫ v in a..b, primeDensity t v‖ ≤ 2*(log 2)⁻¹ := by
  have hc : ∀ {x : ℝ}, 2 ≤ x → 2 ≤ (⌊x⌋₊:ℝ) := fun {x} hx => by
    exact_mod_cast (Nat.le_floor (show ((2:ℕ):ℝ) ≤ x by simpa using hx))
  have ha' := hc ha
  have hb' := hc (ha.trans hab)
  have hsa := primeDensity_short t ha' (Nat.floor_le (by linarith)) (Nat.lt_floor_add_one _).le
  have hsb := primeDensity_short t hb' (Nat.floor_le (by linarith)) (Nat.lt_floor_add_one _).le
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (primeDensity_integrable t (show 1 < (⌊a⌋₊:ℝ) by linarith) (show 1 < a by linarith))
    (primeDensity_integrable t (show 1 < a by linarith) (show 1 < b by linarith))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (primeDensity_integrable t (show 1 < (⌊a⌋₊:ℝ) by linarith) (show 1 < (⌊b⌋₊:ℝ) by linarith))
    (primeDensity_integrable t (show 1 < (⌊b⌋₊:ℝ) by linarith) (show 1 < b by linarith))
  rw [two_mul]
  apply le_trans _ (add_le_add hsa hsb)
  refine le_trans (le_of_eq (congrArg norm ?_)) (norm_sub_le _ _)
  linear_combination (norm:=abel) h2 - h1

end
end AffineElliott
end
