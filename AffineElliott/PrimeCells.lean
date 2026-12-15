module

public import AffineElliott.PrimePole

/-! # Abel summation with the pole subtracted on every unit interval -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla.PrimeTwist ErdosGRH

/-- Discrete derivative of the continuous main term. -/
def poleCell (t : ℝ) (n : ℕ) := ∫ v in ((n:ℝ)-1)..(n:ℝ), powerPhase t v

theorem poleCell_succ (t : ℝ) (n : ℕ) :
    poleCell t (n+1) = ∫ v in (n:ℝ)..(n:ℝ)+1, powerPhase t v := by
  simp [poleCell]

/-- The weighted unit-cell errors have bounded total variation. -/
theorem prime_cells (t : ℝ) {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ‖(∑ n ∈ Icc (a+1) b, (((log n)⁻¹:ℝ):ℂ) * poleCell t n) -
      ∫ v in (a:ℝ)..(b:ℝ), primeDensity t v‖ ≤ (log a)⁻¹ - (log b)⁻¹ := by
  have ha' : 1 < (a:ℝ) := by exact_mod_cast (show 1 < a by omega)
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n han ih =>
    have hn : 1 < (n:ℝ) := ha'.trans_le (by exact_mod_cast han)
    rw [sum_Icc_succ_top (by omega),poleCell_succ,Nat.cast_succ,
      ← intervalIntegral.integral_add_adjacent_intervals (primeDensity_integrable t ha' hn)
        (primeDensity_integrable t hn (by linarith)), add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add ih (primeDensity_cell t hn)).trans (by linarith))

/-- Complex discrepancy before removal of the log weight. -/
def cellDiscrepancy (c : ℕ → ℂ) (t : ℝ) (z : ℂ) (n : ℕ) :=
  (if n.Prime then c n * (log n:ℂ) else 0) - z * poleCell t n

theorem cell_prefix (c : ℕ → ℂ) (t : ℝ) (z : ℂ) {b : ℕ} (hb : 1 ≤ b) :
    (∑ n ∈ Icc 1 b, cellDiscrepancy c t z n) =
      (∑ n ∈ Icc 1 b with n.Prime, c n * (log n:ℂ)) -
        z * (∫ v in (1:ℝ)..(b:ℝ), powerPhase t v) - z * poleCell t 1 := by
  induction b, hb using Nat.le_induction with
  | base => simp [sum_filter,cellDiscrepancy]
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_filter,sum_filter,sum_Icc_succ_top (by omega),
      cellDiscrepancy,poleCell_succ t n,Nat.cast_succ,
      ← intervalIntegral.integral_add_adjacent_intervals (powerPhase_integrable t 1 n)
        (powerPhase_integrable t n (n+1))]
    ring

theorem norm_cell_interval (c : ℕ → ℂ) (t : ℝ) (z : ℂ) {a b : ℕ} {E : ℝ}
    (ha : 2 ≤ a) (hab : a ≤ b)
    (h : ∀ m, a ≤ m → m ≤ b →
      ‖(∑ n ∈ Icc 1 m with n.Prime, c n * (log n:ℂ)) -
       z * (∫ v in (1:ℝ)..(m:ℝ), powerPhase t v)‖ ≤ E) :
    ‖∑ n ∈ Icc (a+1) b, cellDiscrepancy c t z n‖ ≤ 2*E := by
  have hc : (∑ n ∈ Icc 1 a, cellDiscrepancy c t z n) +
      (∑ n ∈ Icc (a+1) b, cellDiscrepancy c t z n) =
      ∑ n ∈ Icc 1 b, cellDiscrepancy c t z n := by
    rw [show Icc (a+1) b = Ioc a b by ext; simp,
      show Icc 1 a = Ioc 0 a by rfl, show Icc 1 b = Ioc 0 b by rfl]
    exact sum_Ioc_consecutive _ (Nat.zero_le _) hab
  rw [eq_sub_of_add_eq' hc,cell_prefix c t z (by omega : 1 ≤ b),
    cell_prefix c t z (by omega : 1 ≤ a), sub_sub_sub_cancel_right,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h b hab le_rfl) (h a le_rfl hab))

theorem norm_prime_discrepancy (c : ℕ → ℂ) (t : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1)
    {a b : ℕ} {E : ℝ} (ha : 2 ≤ a) (hab : a < b)
    (h : ∀ m, a ≤ m → m ≤ b →
      ‖(∑ n ∈ Icc 1 m with n.Prime, c n * (log n:ℂ)) -
       z * (∫ v in (1:ℝ)..(m:ℝ), powerPhase t v)‖ ≤ E) :
    ‖(∑ n ∈ Icc (a+1) b with n.Prime, c n) -
      z * (∫ v in (a:ℝ)..(b:ℝ), primeDensity t v)‖ ≤
      2 * E / log (↑(a+1:ℕ)) + (log a)⁻¹ := by
  have hp : ∀ n : ℕ, a ≤ n → 1 < (n:ℝ) := by
    intro n hn
    exact_mod_cast (show 1 < n by omega)
  have hw := norm_sum_Icc_antitone (cellDiscrepancy c t z) (fun n => (log n)⁻¹)
    (B := 2*E) (show a+1 ≤ b from hab) (inv_nonneg.mpr (log_pos (hp b hab.le)).le)
    (fun n hn _ => log_inv_anti (hp n (by omega)) (by exact_mod_cast Nat.le_succ _))
    (fun n hn hnb => norm_cell_interval c t z ha (by omega)
      (fun m hm hmn => h m hm (hmn.trans hnb)))
  let U := ∑ n ∈ Icc (a+1) b, (((log n)⁻¹:ℝ):ℂ) * poleCell t n
  have he : (∑ n ∈ Icc (a+1) b with n.Prime, c n) - z * U =
      ∑ n ∈ Icc (a+1) b, (((log n)⁻¹:ℝ):ℂ) * cellDiscrepancy c t z n := by
    unfold U
    rw [sum_filter, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl (fun n hn => ?_)
    have hlog := Complex.ofReal_ne_zero.mpr (log_pos (hp n (by have := (mem_Icc.mp hn).1; omega))).ne'
    rw [cellDiscrepancy,Complex.ofReal_inv]
    split <;> field_simp
    ring
  refine (norm_sub_le_norm_sub_add_norm_sub _ (z*U) _).trans (add_le_add ?_ ?_)
  · rw [he,div_eq_inv_mul]
    exact hw
  · rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans
      ((prime_cells t ha hab.le).trans
        (sub_le_self _ (inv_nonneg.mpr (log_pos (hp b hab.le)).le)))

end
end AffineElliott
end
