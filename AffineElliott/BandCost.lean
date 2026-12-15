module

public import AffineElliott.RoughCount

/-! # Reciprocal mass on a logarithmic interval -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {N : ℕ} {y R B : ℝ}

theorem nat_div_cast_le (a b : ℕ) : ((a/b : ℕ):ℝ) ≤ (a:ℝ)/b := by
  by_cases h : 0 < b
  · exact (le_div_iff₀ (Nat.cast_pos.mpr h)).mpr (by exact_mod_cast Nat.div_mul_le_self a b)
  simp [show b = 0 by omega]

/-- A prefix estimate is only needed for the selected d. In particular they
can be restricted to a range where the estimate is known. -/
theorem band_cost {T : Finset ℕ} {f : ℕ → ℝ}
    (hN : 0 < N) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (h : ∀ d ∈ T, 0 < d ∧ d ≤ N ∧ log N - log d ≤ R ∧ 0 ≤ f d)
    (hc : ∀ u : ℕ, ∑ d ∈ T with d ≤ u, f d ≤ B*u) :
    ∑ d ∈ T, f d / d ≤ 2 * B * (1+R) := by
  let W := ⌊exp R⌋₊
  let A := Ioc 0 W
  have h₀ : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have h₁ (d : ℕ) (hd : d ∈ T) :
      f d / d * N ≤ 2 * ∑ u ∈ A, if d ≤ N/u then f d else 0 := by
    obtain ⟨e,l,r,k⟩ := h d hd
    have hd₀ : (0:ℝ) < d := by positivity
    have hl : N/d ≤ W := by
      apply Nat.le_floor
      refine (nat_div_cast_le _ _).trans ?_
      rw [← log_le_iff_le_exp (by positivity),log_div h₀.ne' hd₀.ne']
      exact r
    have ha : A.filter (fun u => d ≤ N/u) = Ioc 0 (N/d) := by
      ext u
      simp only [A,mem_filter,mem_Ioc]
      by_cases hu : 0 < u
      · rw [Nat.le_div_iff_mul_le hu,Nat.le_div_iff_mul_le e,mul_comm d]
        have he : u*d ≤ N ↔ u ≤ N/d := (Nat.le_div_iff_mul_le e).symm
        exact ⟨fun h => ⟨hu,h.2⟩,fun h => ⟨⟨hu,(he.mp h.2).trans hl⟩,h.2⟩⟩
      simp [hu]
    rw [← sum_filter,ha,sum_const,Nat.card_Ioc,tsub_zero,nsmul_eq_mul]
    have hn : N ≤ 2 * (N/d)*d := by
      apply (Nat.lt_mul_div_succ N e).le.trans
      rw [mul_comm _ d]
      exact Nat.mul_le_mul_left d (by have := Nat.div_pos l e; omega)
    rw [div_mul_eq_mul_div,div_le_iff₀ hd₀]
    linarith only [mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ 2 * (↑(N/d : ℕ):ℝ)*d by
      exact_mod_cast hn) k]
  have h₂ : ∑ u ∈ A, 1/(u:ℝ) ≤ 1+R := by
    have hW : 1 ≤ W := Nat.le_floor (by simpa using one_le_exp_iff.mpr hR)
    rw [harmonic_prefix]
    refine (harmonic_le_one_add_log W).trans (by
      have hl := log_le_log (show (0:ℝ)<W by positivity) (Nat.floor_le (exp_pos R).le)
      rw [log_exp] at hl
      linarith)
  apply le_of_mul_le_mul_right _ h₀
  calc
    _ ≤ 2 * ∑ d ∈ T, ∑ u ∈ A, if d ≤ N/u then f d else 0 := by
      rw [sum_mul,mul_sum]
      exact sum_le_sum h₁
    _ ≤ 2 * ∑ u ∈ A, (B*N)*(1/(u:ℝ)) := by
      rw [sum_comm]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => ?_) (by norm_num)
      rw [← sum_filter]
      exact (hc _).trans ((mul_le_mul_of_nonneg_left (nat_div_cast_le _ _) hB).trans_eq (by ring))
    _ ≤ _ := by rw [← mul_sum]; linarith [mul_le_mul_of_nonneg_left h₂ (mul_nonneg hB h₀.le)]

/-- Reciprocal cost of nontrivial rough parts in the last R logarithmic units. -/
theorem rough_band {T : Finset ℕ} (hy : 1 ≤ y) (hl : 1 ≤ log y) (hN : 0 < N)
    (hR : 0 ≤ R) (h : ∀ d ∈ T, d ∈ roughTail y N ∧ log N - log d ≤ R) :
    ∑ d ∈ T, 1 / (d:ℝ) ≤ 64 * (1+R) / log y := by
  have hs := zero_lt_one.trans_le hl
  refine le_trans (band_cost (f:=fun _ => 1) hN hR (B:=32/log y) (by positivity) ?_ ?_)
    (by exact le_of_eq (by ring))
  · intro d hd
    obtain ⟨l,r,_⟩ := mem_roughTail.mp (h d hd).1
    exact ⟨by omega,r,(h d hd).2,zero_le_one⟩
  · intro u
    rw [sum_const,nsmul_eq_mul,mul_one]
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (rough_count hy hl u)
    intro d hd
    obtain ⟨e,l⟩ := mem_filter.mp hd
    obtain ⟨r,_,k⟩ := mem_roughTail.mp (h d e).1
    exact mem_roughTail.mpr ⟨r,l,k⟩

theorem rough_window {T : Finset ℕ} (hy : 1 ≤ y) (hl : 1 ≤ log y) (hN : 0 < N)
    (hR : 0 ≤ R) (h : ∀ d ∈ T, d ∈ largeParts y N ∧ log N - log d ≤ R) :
    ∑ d ∈ T, 1 / (d:ℝ) ≤ 1 + 64 * (1+R) / log y := by
  have e : ∑ d ∈ T.erase 1, 1 / (d:ℝ) ≤ 64 * (1+R) / log y := by
    refine rough_band hy hl hN hR (fun d hd => ?_)
    obtain ⟨l,r⟩ := mem_erase.mp hd
    exact ⟨mem_erase.mpr ⟨l,(h d r).1⟩,(h d r).2⟩
  by_cases h₁ : 1 ∈ T
  · rw [← sum_erase_add _ _ h₁,Nat.cast_one,div_one]
    linarith
  rw [erase_eq_of_notMem h₁] at e
  linarith

end
end AffineElliott
end
