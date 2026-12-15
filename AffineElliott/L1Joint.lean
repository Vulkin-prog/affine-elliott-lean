module

public import AffineElliott.Joint

/-! # Transferring mean error to an affine product -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M N : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {I : Finset ℕ} {X : ℝ}
    {w : ℕ → ℂ} {F G : Fin k → ℕ → ℂ}

theorem prod_unit_bound {ι : Type*} {s : Finset ι} {f : ι → ℂ}
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∏ i ∈ s, f i‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) hf

theorem prod_change {ι : Type*} {f g : ι → ℂ} (s : Finset ι)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i-g i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h₁ := hf a (mem_insert_self _ _)
    have h₂ (i) (hi : i ∈ s) := hf i (mem_insert_of_mem hi)
    have h₃ (i) (hi : i ∈ s) := hg i (mem_insert_of_mem hi)
    rw [prod_insert ha,prod_insert ha,sum_insert ha]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (f a * ∏ i ∈ s, g i) _).trans
    rw [← mul_sub,← sub_mul,norm_mul,norm_mul,add_comm]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (prod_unit_bound h₃))
      ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans (ih h₂ h₃))

theorem lin_sum_le {A : ℕ} {B : ℤ} {u : ℕ → ℝ}
    (ha : 0 < A) (h : ∀ n ∈ I, lin A B n ∈ Ioc 0 N)
    (hu : ∀ n, 0 < n → 0 ≤ u n) :
    ∑ n ∈ I, u (lin A B n) ≤ ∑ n ∈ Ioc 0 N, u n := by
  refine sum_le_sum_of_injOn (lin A B) ?_ (image_subset_iff.mpr h)
    (fun _ _ => le_rfl) (fun n hn _ => hu n (mem_Ioc.mp hn).1)
  exact fun m hm _ _ he => lin_strict_on ha (mem_Ioc.mp (h m hm)).1 he

theorem joint_change (ha : Forms a b) (hw : Weight M w)
    (h : ∀ n ∈ I, ∀ j, lin (a j) (b j) n ∈ Ioc 0 N)
    (hf : ∀ j n, 0 < n → ‖F j n‖ ≤ 1) (hg : ∀ j n, 0 < n → ‖G j n‖ ≤ 1) :
    ‖joint a b F w I - joint a b G w I‖ ≤ ∑ j, ∑ n ∈ Ioc 0 N, ‖F j n - G j n‖ := by
  rw [joint,joint,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ n ∈ I, ∑ j, ‖F j (lin (a j) (b j) n) - G j (lin (a j) (b j) n)‖ := by
      refine sum_le_sum fun n hn => ?_
      rw [← mul_sub,norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (hw.2 n)).trans
      exact prod_change _ (fun j _ => hf j _ (mem_Ioc.mp (h _ hn j)).1)
        (fun j _ => hg j _ (mem_Ioc.mp (h _ hn j)).1)
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun j _ => lin_sum_le (u:=fun n => ‖F j n - G j n‖)
        (ha.2.1 j) (fun n hn => h n hn j) (fun _ _ => norm_nonneg _)

/-- A uniform height bound for all positive arguments in the chosen dyadic range. -/
def formSize (a : Fin k → ℕ) (b : Fin k → ℤ) := 1 + ∑ j, (2*a j+(b j).natAbs)

theorem formSize_pos (a : Fin k → ℕ) (b : Fin k → ℤ) : 0 < formSize a b :=
  Nat.add_pos_left one_pos _

theorem formSize_le (a : Fin k → ℕ) (b : Fin k → ℤ) (j : Fin k) :
    2*a j+(b j).natAbs < formSize a b := by
  have h := single_le_sum (f:=fun i => 2*a i+(b i).natAbs)
    (fun _ _ => Nat.zero_le _) (mem_univ j)
  unfold formSize
  omega

theorem lin_in_scale (ha : Forms a b) (hx : (formSize a b:ℝ) ≤ X) (hi : InScale X I) :
    ∀ n ∈ I, ∀ j, lin (a j) (b j) n ∈ Ioc 0 ⌊formSize a b * X⌋₊ := by
  intro n hn j
  have h := formSize_le a b j
  have h' := Nat.le_mul_of_pos_left n (ha.2.1 j)
  have hn' : formSize a b ≤ n := by exact_mod_cast hx.trans (hi.2 n hn).1
  have hp : 0 < lin (a j) (b j) n := by unfold lin; rw [← Nat.cast_mul]; omega
  refine mem_Ioc.mpr ⟨hp,Nat.le_floor ?_⟩
  have hu : lin (a j) (b j) n ≤ a j*n+(b j).natAbs := by
    unfold lin
    rw [← Nat.cast_mul]
    omega
  have h₀ : 1 ≤ X := (show (1:ℝ) ≤ formSize a b by exact_mod_cast formSize_pos a b).trans hx
  have hx' := zero_le_one.trans h₀
  refine (Nat.cast_le.mpr hu).trans ?_
  rw [Nat.cast_add,Nat.cast_mul]
  have he : 2*(a j:ℝ)+(b j).natAbs ≤ formSize a b := by exact_mod_cast h.le
  linarith only [mul_le_mul_of_nonneg_right he hx',
    mul_le_mul_of_nonneg_left (hi.2 n hn).2 (Nat.cast_nonneg (a j)),
    mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (b j).natAbs)]

end
end AffineElliott
end
