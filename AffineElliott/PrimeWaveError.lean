module

public import AffineElliott.PrimeWave

/-! # A uniform high-prime error with reciprocal prime weights -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
open Chowla.PrimeTwist (norm_sum_Icc_antitone conductorLog dyadic_error_le two_le_conductorLog)
namespace Bias
variable {q : ℕ} [NeZero q] {a b : ℕ} {A X t : ℝ}

def reciprocalError (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :=
  ((((n:ℝ)⁻¹ * (log n)⁻¹:ℝ)):ℂ) *
    cellDiscrepancy (twist χ t) t (if χ = 1 then 1 else 0) n

theorem error_identity (χ : DirichletCharacter ℂ q) (t : ℝ)
    (ha : 2 ≤ a) (b : ℕ) :
    (∑ n ∈ Icc (a+1) b, reciprocalError χ t n) =
      (∑ p ∈ Icc (a+1) b with p.Prime, twist χ t p / p) -
        (if χ = 1 then 1 else 0) * ∑ n ∈ Icc (a+1) b, weightedCell t n := by
  rw [sum_filter,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hm : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by have := (mem_Icc.mp hn).1; omega)
  have hlog := Complex.ofReal_ne_zero.mpr (log_pos hm).ne'
  simp only [reciprocalError,weightedCell,cellDiscrepancy,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_natCast]
  split_ifs <;> field_simp <;> ring

def expense (A X : ℝ) := 4 + 144000 * ((2*A+7)*log X)^3

theorem expense_pos (hA : 0 ≤ A) (hX : 2 ≤ X) : 0 < expense A X := by
  have := log_pos (show 1 < X by linarith)
  unfold expense
  positivity

theorem dyadic_error (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 0 ≤ A) (hX : 2 ≤ X) (ha : 2 ≤ a) (hd : (a:ℝ) ≤ X)
    (hab : a < b) (hb : b ≤ 2*a) (χ : DirichletCharacter ℂ q)
    (hq : (q:ℝ) ≤ X^A) (ht : |t| ≤ X^A) :
    ‖∑ n ∈ Icc (a+1) b, reciprocalError χ t n‖ ≤ expense A X / √a := by
  have h₂ : (2:ℝ) ≤ a := by exact_mod_cast ha
  have h₀ : 0 < (a:ℝ) := by linarith
  have hL := two_le_conductorLog (N:=q) t (show 1 ≤ 2*(a:ℝ) by linarith)
  have hL' : 0 ≤ conductorLog q t (2*a) := by linarith
  let E := 9000 * √(2*(a:ℝ)+1) * (conductorLog q t (2*a))^3 * log (2*a+6)
  have hE : 0 ≤ E := by
    have := log_nonneg (show 1 ≤ 2*(a:ℝ)+6 by linarith)
    unfold E
    positivity
  have hp (n : ℕ) (hn : a ≤ n) : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hw := norm_sum_Icc_antitone
    (cellDiscrepancy (twist χ t) t (if χ = 1 then 1 else 0))
    (fun n => (n:ℝ)⁻¹ * (log n)⁻¹) (B:=2*(1+E)) (show a+1 ≤ b from hab)
    (mul_nonneg (by positivity) (inv_nonneg.mpr (log_pos (hp b hab.le)).le))
    (fun n hn _ => by
      have hn' := hp n (by omega)
      have hnn : (n:ℝ) ≤ (↑(n+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ n
      exact mul_le_mul (inv_anti₀ (by linarith) hnn) (log_inv_anti hn' hnn)
        (inv_nonneg.mpr (log_pos (hn'.trans_le hnn)).le) (by positivity))
    (by
      intro n hn hnb
      refine norm_cell_interval _ _ _ ha (by omega) fun m hm hmn => ?_
      exact sharp_prime_prefix hGRH χ t (by omega) (by exact_mod_cast
        (show m ≤ 2*a by omega)))
  apply hw.trans
  have hm : (a:ℝ) ≤ (↑(a+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ a
  have hlog := log_pos (hp a le_rfl)
  have hw' := mul_le_mul (inv_anti₀ h₀ hm) (log_inv_anti (hp a le_rfl) hm)
    (inv_nonneg.mpr (log_pos ((hp a le_rfl).trans_le hm)).le) (by positivity)
  refine (mul_le_mul_of_nonneg_right hw' (by positivity : 0 ≤ 2*(1+E))).trans ?_
  have hc := conductor_polynomial hX hA h₂ (by nlinarith : (a:ℝ) ≤ X^2) hq ht
  have he : 2*E / log a ≤ 144000 * √a * ((2*A+7)*log X)^3 :=
    (dyadic_error_le h₂ t q).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hL' hc _) (by positivity))
  have hi : 2 / log a ≤ 4 := by
    rw [div_eq_mul_inv]
    linarith [(log_inv_anti (show (1:ℝ)<2 by norm_num) h₂).trans inv_log_two]
  have hs : 1 ≤ √a := by exact Real.one_le_sqrt.mpr (by linarith)
  calc
    _ = (2/log a + 2*E/log a) / a := by ring
    _ ≤ (expense A X * √a) / a := by
      apply div_le_div_of_nonneg_right _ h₀.le
      unfold expense
      linarith
    _ = _ := by
      have hs₀ : 0 < √a := by linarith
      field_simp
      rw [Real.sq_sqrt h₀.le]


theorem dyadic_chain {a b : ℕ} {g : ℕ → ℂ} {C : ℝ} (hc : 0 ≤ C) (ha : 2 ≤ a)
    (h : ∀ l r : ℕ, a ≤ l → l < r → r ≤ 2*l → r ≤ b →
      ‖∑ n ∈ Icc (l+1) r, g n‖ ≤ C / √l) :
    ‖∑ n ∈ Icc (a+1) b, g n‖ ≤ 4*C / √a := by
  by_cases hab : a < b
  · by_cases hb : b ≤ 2*a
    · exact (h _ _ le_rfl hab hb le_rfl).trans
        (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have h₁ := h a (2*a) le_rfl (by omega) le_rfl (by omega)
    have h₂ := dyadic_chain (g:=g) (b:=b) hc (show 2 ≤ 2*a by omega)
      (fun l r hl => h l r (by omega))
    have he : (∑ n ∈ Icc (a+1) b, g n) = (∑ n ∈ Icc (a+1) (2*a), g n) +
        ∑ n ∈ Icc (2*a+1) b, g n := by
      have hc (l r : ℕ) : Icc (l+1) r = Ioc l r := by ext; simp
      simp only [hc]
      exact (sum_Ioc_consecutive g (by omega : a ≤ 2*a) (by omega : 2*a ≤ b)).symm
    rw [he]
    apply (norm_add_le _ _).trans
    apply (add_le_add h₁ h₂).trans
    have ha₀ : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
    have hs : 4*√a ≤ 3*√(↑(2*a:ℕ):ℝ) := by
      rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,
        Real.sq_sqrt ha₀.le,Real.sq_sqrt (by positivity)]
      push_cast
      linarith
    have hd : 4*C / √(↑(2*a:ℕ):ℝ) ≤ 3*C/√a := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hs hc]
    linarith [show C / √a + 3*C / √a = 4*C / √a by ring]
  · rw [Icc_eq_empty_of_lt (by omega), sum_empty,norm_zero]
    positivity
termination_by b-a

theorem full_error (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 0 ≤ A) (hX : 2 ≤ X) (ha : 2 ≤ a) (hb : (b:ℝ) ≤ X)
    (χ : DirichletCharacter ℂ q) (hq : (q:ℝ) ≤ X^A) (ht : |t| ≤ X^A) :
    ‖∑ n ∈ Icc (a+1) b, reciprocalError χ t n‖ ≤ 4*expense A X / √a := by
  apply dyadic_chain (expense_pos hA hX).le ha
  intro l r hl hlr hu hr
  exact dyadic_error hGRH hA hX (ha.trans hl)
    ((Nat.cast_le.mpr (hlr.le.trans hr)).trans hb) hlr hu χ hq ht

end Bias

end
end AffineElliott
end
