module

public import AffineElliott.BandCost
public import AffineElliott.SmoothTail

/-! # Localization to a single smooth sum with large mean -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {N : ℕ} {y U : ℝ} {f B w : ℕ → ℂ}

theorem smallParts_le (N : ℕ) (y : ℝ) : ((smallParts y N).card:ℝ) ≤ N := by
  exact_mod_cast (card_le_card (show smallParts y N ⊆ Ioc 0 N from filter_subset _ _)).trans
    (by simp)

theorem div_log_lower {d : ℕ} (hd : 0 < d) (hn : d ≤ N) :
    log N - log d - 1 ≤ log (N/d : ℕ) := by
  have h₀ : (0:ℝ) < N := Nat.cast_pos.mpr (hd.trans_le hn)
  have h₁ : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have h₂ : (0:ℝ) < ↑(N/d : ℕ) := Nat.cast_pos.mpr (Nat.div_pos hn hd)
  have he : N ≤ 2 * d * (N/d) := by
    apply (Nat.lt_mul_div_succ N hd).le.trans
    rw [mul_assoc,mul_left_comm]
    exact Nat.mul_le_mul_left d (by have := Nat.div_pos hn hd; omega)
  have h := log_le_log h₀ (show (N:ℝ) ≤ 2 * d * ↑(N/d : ℕ) by exact_mod_cast he)
  rw [log_mul (by positivity) h₂.ne',log_mul (by positivity) h₁.ne'] at h
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem short_mass {T : Finset ℕ} (hN : 0 < N) (hy : 1 ≤ y) (hU : 2 ≤ U)
    (hs : U ≤ log y) (hL : log y / U ≤ log N)
    (h : ∀ d ∈ T, d ∈ largeParts y N ∧ log N - log d < log y / U) :
    ∑ d ∈ T, ((smallParts y (N/d)).card:ℝ) ≤ 128/U * N := by
  have hu : 0 < U := by linarith
  have hl := hu.trans_le hs
  have he : ∑ d ∈ T, 1/(d:ℝ) ≤ 64 * (1+log y/U) / log y := by
    refine rough_band hy (by linarith) hN (by positivity) ?_
    intro d hd
    obtain ⟨e,r⟩ := h d hd
    refine ⟨mem_erase.mpr ⟨?_,e⟩,r.le⟩
    rintro rfl
    rw [Nat.cast_one,log_one,sub_zero] at r
    exact r.not_ge hL
  have hk : 64 * (1+log y/U) / log y ≤ 128/U := by
    field_simp
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (he.trans hk) (Nat.cast_nonneg N))
  rw [sum_mul]
  exact sum_le_sum fun d _ => (smallParts_le _ _).trans
    ((nat_div_cast_le N d).trans_eq (by ring))

theorem middle_mass {T : Finset ℕ} (hN : 0 < N) (hy : 1 ≤ y) (hU : 2 ≤ U)
    (hs : U ≤ log y) (h : ∀ d ∈ T, d ∈ largeParts y N ∧ log N - log d ≤ U * log y) :
    ∑ d ∈ T, ((N/d:ℕ):ℝ) ≤ 130 * U * N := by
  have hu : 0 < U := by linarith
  have hl := hu.trans_le hs
  have he := rough_window hy (by linarith) hN (show 0 ≤ U * log y by positivity) h
  have hk : 1 + 64 * (1+U*log y)/log y ≤ 130*U := by
    field_simp
    nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (he.trans hk) (Nat.cast_nonneg N))
  rw [sum_mul]
  exact sum_le_sum fun d _ => (nat_div_cast_le N d).trans_eq (by ring)

theorem central_charge {g : ℕ → ℝ}
    (hN : 0 < N) (hy : 1 ≤ y) (hU : 2 ≤ U)
    (hs : U ≤ log y) (hL : log y / U ≤ log N)
    (h : ∀ d ∈ largeParts y N, g d ≤ (smallParts y (N/d)).card)
    (hc : ∀ d ∈ largeParts y N, log y / U ≤ log N - log d →
      log N - log d < U * log y → g d ≤ (↑(N/d:ℕ):ℝ) / U^2) :
    ∑ d ∈ largeParts y N, g d ≤ 264 / U * N := by
  have hu : 0 < U := by linarith
  let T := (largeParts y N).filter fun d : ℕ => ¬ log N - log d < log y / U
  let E := (largeParts y N).filter fun d : ℕ => log N - log d < log y / U
  let C := T.filter fun d : ℕ => log N - log d < U*log y
  let D := T.filter fun d : ℕ => ¬ log N - log d < U*log y
  have h₁ : ∑ d ∈ E, g d ≤ 128/U*N :=
    (sum_le_sum fun d hd => h d (mem_filter.mp hd).1).trans
      (short_mass hN hy hU hs hL fun _ hd => mem_filter.mp hd)
  have h₂ : ∑ d ∈ D, g d ≤ 6/U*N := by
    refine (sum_le_sum fun d hd => h d (mem_filter.mp (mem_filter.mp hd).1).1).trans
      (long_tail hN hy (by linarith) hu ?_)
    intro d hd
    obtain ⟨e,k⟩ := mem_filter.mp hd
    exact ⟨(mem_filter.mp e).1,le_of_not_gt k⟩
  have h₃ : ∑ d ∈ C, g d ≤ 130/U*N := by
    calc
      _ ≤ ∑ d ∈ C, (↑(N/d:ℕ):ℝ)/U^2 := by
        refine sum_le_sum fun d hd => ?_
        obtain ⟨e,k⟩ := mem_filter.mp hd
        have l := mem_filter.mp e
        exact hc d l.1 (le_of_not_gt l.2) k
      _ ≤ 130*U*N/U^2 := by
        rw [← sum_div]
        exact div_le_div_of_nonneg_right (middle_mass hN hy hU hs (fun _ hd =>
          ⟨(mem_filter.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2.le⟩)) (by positivity)
      _ = _ := by field_simp
  have ht : ∑ d ∈ largeParts y N, g d =
      (∑ d ∈ E, g d) + ((∑ d ∈ C, g d) + ∑ d ∈ D, g d) := by
    unfold C D
    rw [sum_filter_add_sum_filter_not]
    unfold E T
    rw [sum_filter_add_sum_filter_not]
  rw [ht]
  exact (add_le_add h₁ (add_le_add h₃ h₂)).trans_eq (by ring)

/-- Finite inverse step for a single marked mean. No multiplicativity is needed
for f here and B is unrestricted apart from its norm. -/
theorem central_smooth (hN : 0 < N) (hy : 1 ≤ y) (hU : 2 ≤ U)
    (hs : U ≤ log y) (hL : log y / U ≤ log N)
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1) (hw : CompleteDisk w)
    (hl : 264 / U * N < ‖∑ n ∈ Ioc 0 N, marked y f B n * w n‖) :
    ∃ v : ℕ, 0 < v ∧ v ≤ N ∧ log y / U - 1 ≤ log v ∧
      (v:ℝ) / U^2 < ‖∑ n ∈ smallParts y v, f n * w n‖ := by
  rw [group_marked _ _ _ _ _ hw.2.2] at hl
  by_contra! h
  apply hl.not_ge
  apply le_trans (norm_sum_le _ _)
  refine le_trans (sum_le_sum (g:=fun d => ‖∑ u ∈ smallParts y (N/d), f u * w u‖)
    (fun d hd => ?_)) (central_charge hN hy hU hs hL ?_ ?_)
  · have hd' := (mem_large.mp hd).1.1
    rw [norm_mul,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_right (norm_nonneg _) (hw.2.1 d hd')).trans (hB d hd'))
  · intro d _
    apply le_trans (norm_sum_le _ _)
    apply sum_le_card_nsmul _ _ 1 (fun n hn => ?_) |>.trans
    · simp
    have hn' := (mem_small.mp hn).1.1
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw.2.1 n hn')).trans (hf n hn')
  · intro d hd e _
    obtain ⟨⟨r,t⟩,_⟩ := mem_large.mp hd
    exact h _ (Nat.div_pos t r) (Nat.div_le_self _ _) (by linarith [div_log_lower r t])

end
end AffineElliott
end
