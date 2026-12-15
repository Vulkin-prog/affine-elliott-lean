module

public import Chowla.Tuning.Correction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Mean variation of a corrected character -/
@[expose] public noncomputable section
open Finset Filter
namespace Chowla.Tuning
open PrimeTwist.Spectrum

lemma shift_majorant (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    {M L a : ℕ} (h : M+a ≤ L) :
    ∑ n ∈ Ioc 0 M, g (n+a) ≤ ∑ n ∈ Ioc 0 L, g n := by
  rw [← sum_image (f := g)
    (show Set.InjOn (fun n => n+a) (↑(Ioc 0 M)) from fun _ _ _ _ e => Nat.add_right_cancel e)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hg i)
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  simp only [mem_Ioc] at hj ⊢
  omega

lemma norm_telescope (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

lemma base_step (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖base t (n+1) - base t n‖ ≤
      |t| * (Real.log (n+1 : ℕ) - Real.log n) := by
  let x := Real.log (n+1 : ℕ) - Real.log n
  have hx : 0 ≤ x := sub_nonneg.mpr (Real.log_le_log (by positivity)
    (Nat.cast_le.mpr (Nat.le_succ n)))
  have e : base t (n+1) - base t n = (osc t x - 1)*base t n := by
    rw [sub_mul,one_mul,base,base,← osc_add]
    simp [x]
  rw [e,norm_mul,norm_base,mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hx,mul_comm]

lemma base_variation (t : ℝ) (M : ℕ) :
    ∑ n ∈ Ioc 0 M, ‖base t (n+1)-base t n‖ ≤ |t| * Real.log (M+1:ℕ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le M)]
    exact (add_le_add ih (base_step t (Nat.succ_pos M))).trans_eq (by rw [← mul_add,add_sub_cancel])

def variation (w : ℕ → ℂ) (M : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 M, ‖w (n+1) - w n‖

theorem tuned_variation {P : Finset ℕ} {z : ℕ → ℂ} {δ t : ℝ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hz : ∀ p ∈ P, ‖z p‖ = 1)
    (hd : 0 ≤ δ) (he : ∀ p ∈ P, ‖base t p - z p‖ ≤ δ) (M : ℕ) :
    variation (tuned P z t) M ≤ 2 * (P.card * (((M:ℝ)+1)*δ)) +
        |t| * Real.log (M+1:ℕ) := by
  let f := tuned P z t
  let g := fun n => ‖f n - base t n‖
  have hT := tuned_total hp hz hd he (M+1)
  rw [Nat.cast_add,Nat.cast_one] at hT
  have h₁ : (∑ n ∈ Ioc 0 M, g (n+1)) ≤ P.card * (((M:ℝ)+1)*δ) :=
    (shift_majorant g (fun _ => norm_nonneg _) le_rfl).trans hT
  have h₂ : (∑ n ∈ Ioc 0 M, g n) ≤ P.card * (((M:ℝ)+1)*δ) :=
    (shift_majorant g (fun _ => norm_nonneg _) (a := 0) (Nat.le_succ M)).trans hT
  have h (n) : ‖f (n+1) - f n‖ ≤ g (n+1) + (‖base t (n+1)-base t n‖ + g n) := by
    refine (norm_telescope _ (base t (n+1)) _).trans (add_le_add le_rfl ?_)
    exact (norm_telescope _ (base t n) _).trans_eq (by rw [norm_sub_rev (base t n) (f n)])
  refine (sum_le_sum (s := Ioc 0 M) fun n _ => h n).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  linarith only [h₁,h₂,base_variation t M]

lemma variation_shift (w : ℕ → ℂ) {M L a : ℕ} (h : M+a ≤ L) :
    ∑ n ∈ Ioc 0 M, ‖w (n+a) - w n‖ ≤ a * variation w L := by
  induction a with
  | zero => simp
  | succ a ih =>
    refine (sum_le_sum (s := Ioc 0 M) fun n _ =>
      norm_telescope (w (n+(a+1))) (w (n+a)) (w n)).trans ?_
    rw [sum_add_distrib,Nat.cast_succ,add_mul,one_mul,add_comm ((a:ℝ)*_)]
    refine add_le_add ?_ (ih (by omega))
    simp only [← Nat.add_assoc]
    exact shift_majorant (fun m => ‖w (m+1)-w m‖) (fun _ => norm_nonneg _)
      (a := a) (by omega)

end Chowla.Tuning
