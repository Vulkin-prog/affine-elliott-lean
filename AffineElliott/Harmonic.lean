module

public import AffineElliott.Dyadic

/-! # A uniform transfer to arbitrary windows of large harmonic mass -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- Ordinary prefix average, with value zero for the empty prefix. -/
def average (g : ℕ → ℂ) (N : ℕ) := partialSum g N / (N:ℂ)

/-- Harmonic mass of the integer window (a,b]. -/
def mass (a b : ℕ) := ∑ n ∈ Ioc a b, 1/(n:ℝ)

/-- Unnormalized logarithmic window. -/
def logSum (g : ℕ → ℂ) (a b : ℕ) := ∑ n ∈ Ioc a b, g n/(n:ℂ)

/-- Normalized harmonic sample, with value zero on an empty window. -/
def logMean (g : ℕ → ℂ) (U V : ℝ) := logSum g ⌊U⌋₊ ⌊V⌋₊ / (mass ⌊U⌋₊ ⌊V⌋₊:ℂ)

theorem average_mul (g : ℕ → ℂ) (n : ℕ) :
    average g n * (n:ℂ) = partialSum g n := by
  by_cases hn : n = 0
  · simp [hn,partialSum]
  exact div_mul_cancel₀ _ (by exact_mod_cast hn)

theorem average_cap {g : ℕ → ℂ} {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hn : ‖partialSum g n‖ ≤ C*n) : ‖average g n‖ ≤ C := by
  by_cases h : n = 0
  · simpa [average,h]
  rw [average,norm_div,Complex.norm_natCast]
  exact (div_le_iff₀ (by positivity)).mpr hn

theorem average_norm {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (n : ℕ) :
    ‖average g n‖ ≤ 1 :=
  average_cap zero_le_one (by simpa using prefix_norm hg n)

theorem abel_step (g : ℕ → ℂ) (b : ℕ) :
    g (b+1)/((b+1:ℕ):ℂ) =
      average g (b+1)-average g b + average g b/((b+1:ℕ):ℂ) := by
  have h := prefix_split g (Nat.le_succ b)
  rw [show Ioc b (b+1) = {b+1} by ext n; simp,sum_singleton] at h
  have hn := average_mul g (b+1)
  rw [h,← average_mul g b] at hn
  have h0 : ((b+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b
  apply (div_eq_iff h0).mpr
  rw [add_mul,div_mul_cancel₀ _ h0,sub_mul, hn,Nat.cast_succ]
  ring

/-- Exact complex summation by parts. -/
theorem abel_window (g : ℕ → ℂ) {a b : ℕ} (hab : a≤b) :
    logSum g a b = average g b - average g a +
      ∑ n ∈ Ioc a b, average g (n-1)/(n:ℂ) := by
  unfold logSum
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ioc_succ_top hb,sum_Ioc_succ_top hb,ih,abel_step,Nat.add_sub_cancel]
    ring

/-- A finite estimate that is uniform in the window and in every function
sharing the same threshold for its ordinary means. -/
theorem log_bound {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) {a b N : ℕ}
    (hab : a≤b) {ε : ℝ} (he : 0≤ε) (h : ∀ n≥N, ‖partialSum g n‖ ≤ ε*n) :
    ‖logSum g a b‖ ≤ 2 + N + ε*mass a b := by
  rw [abel_window g hab]
  have h₀ : ‖average g b - average g a‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [average_norm hg b,average_norm hg a])
  refine (norm_add_le _ _).trans ((add_le_add h₀ ?_).trans_eq (add_assoc 2 (N:ℝ) _).symm)
  let I := Ioc a b
  calc
    _ ≤ ∑ n ∈ I, ((if n ≤ N then (1:ℝ) else 0)+ε*(1/n)) := by
      refine norm_sum_le_of_le _ fun n hn => ?_
      have hp := (mem_Ioc.mp hn).1
      have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1≤n by omega)
      rw [norm_div,Complex.norm_natCast]
      split_ifs with u
      · exact le_trans (div_le_self (norm_nonneg _) h1)
          ((average_norm hg _).trans (le_add_of_nonneg_right (by positivity)))
      · rw [zero_add,← mul_div_assoc,mul_one]
        exact div_le_div_of_nonneg_right (average_cap he (h _ (by omega))) (by positivity)
    _ ≤ _ := by
      have hs : I.filter (fun n => n≤N) ⊆ Icc 1 N := by
        intro n hn
        obtain ⟨hn,hN⟩ := mem_filter.mp hn
        have := (mem_Ioc.mp hn).1
        exact mem_Icc.mpr ⟨by omega,hN⟩
      rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact add_le_add (Nat.cast_le.mpr (by simpa using card_le_card hs)) le_rfl

theorem large_mass {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) {U V : ℝ} {N : ℕ}
    (hab : U≤V) {ε : ℝ} (he : 0<ε) (h : ∀ n≥N, ‖partialSum g n‖ ≤ ε*n)
    (hm : (2+(N:ℝ))/ε < mass ⌊U⌋₊ ⌊V⌋₊) :
    ‖logMean g U V‖ < 2*ε := by
  have hp := lt_trans (by positivity : (0:ℝ)<(2+(N:ℝ))/ε) hm
  rw [logMean,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_lt_iff₀ hp]
  linarith [log_bound hg (Nat.floor_mono hab) he.le h,(div_lt_iff₀ he).mp hm]

end
end AffineElliott
end
