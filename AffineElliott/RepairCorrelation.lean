module

public import AffineElliott.PrimeRepair
public import AffineElliott.FiniteArrayInverse
public import AffineElliott.L1Joint

/-! # Stability of an affine correlation under dilation errors -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla (Signal)
variable {s a₀ M N : ℕ} {a : Fin s → ℕ} {b₀ : ℤ} {b : Fin s → ℤ}
    {σ τ : Signal} {F G : Fin s → Signal} {w : ℕ → ℂ} {I : Finset ℕ}
    {x D E Y C ε : ℝ}

/-- A numerical bound on each form works even when the remaining forms coincide. -/
theorem lin_range (h₀ : 0 < a₀) (hc : 2*(a₀:ℝ)+b₀.natAbs+1 ≤ C)
    (hx : C ≤ x) (hi : InScale x I) :
    ∀ n ∈ I, lin a₀ b₀ n ∈ Ioc 0 ⌊C*x⌋₊ := by
  intro n hn
  obtain ⟨h₁,h₂⟩ := hi.2 n hn
  have h₃ : (b₀.natAbs:ℝ) < n := by linarith [Nat.cast_nonneg (α:=ℝ) a₀]
  have h₄ : b₀.natAbs < n := by exact_mod_cast h₃
  have h₅ := Nat.le_mul_of_pos_left n h₀
  have h₆ : 0 < lin a₀ b₀ n := by unfold lin; rw [← Nat.cast_mul]; omega
  refine mem_Ioc.mpr ⟨h₆,Nat.le_floor ?_⟩
  have hu : lin a₀ b₀ n ≤ a₀*n+b₀.natAbs := by unfold lin; rw [← Nat.cast_mul]; omega
  refine (Nat.cast_le.mpr hu).trans ?_
  rw [Nat.cast_add,Nat.cast_mul]
  have h : 1 ≤ x := by linarith [Nat.cast_nonneg (α:=ℝ) a₀,Nat.cast_nonneg (α:=ℝ) b₀.natAbs]
  linarith only [mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ x),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) a₀),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) b₀.natAbs),h]

theorem anchored_change (h₀ : 0 < a₀) (ha : ∀ j, 0 < a j)
    (hw : Weight M w) (h : ∀ n ∈ I, lin a₀ b₀ n ∈ Ioc 0 N)
    (h' : ∀ j, ∀ n ∈ I, lin (a j) (b j) n ∈ Ioc 0 N) :
    ‖anchoredSum a₀ b₀ a b σ.value (fun j => (F j).value) w I -
      anchoredSum a₀ b₀ a b τ.value (fun j => (G j).value) w I‖ ≤
      (∑ n ∈ Ioc 0 N, ‖σ.value n - τ.value n‖) +
      ∑ j, ∑ n ∈ Ioc 0 N, ‖(F j).value n - (G j).value n‖ := by
  unfold anchoredSum
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (b:=∑ n ∈ I,
    (‖σ.value (lin a₀ b₀ n) - τ.value (lin a₀ b₀ n)‖ +
    ∑ j, ‖(F j).value (lin (a j) (b j) n) - (G j).value (lin (a j) (b j) n)‖)) ?_ ?_)
  · refine sum_le_sum fun n _ => ?_
    rw [mul_assoc,mul_assoc,← mul_sub,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hw.2 n)).trans ?_
    refine (norm_sub_le_norm_sub_add_norm_sub _ (τ.value (lin a₀ b₀ n) *
      ∏ j, (F j).value (lin (a j) (b j) n)) _).trans ?_
    rw [← sub_mul,← mul_sub,norm_mul,norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _)
      (prod_unit_bound fun j _ => (F j).bound _))
      ((mul_le_of_le_one_left (norm_nonneg _) (τ.bound _)).trans
        (prod_change _ (fun j _ => (F j).bound _) (fun j _ => (G j).bound _)))
  rw [sum_add_distrib,sum_comm (s:=I) (t:=univ)]
  exact add_le_add (lin_sum_le (u:=fun n => ‖σ.value n - τ.value n‖) h₀ h
    (fun _ _ => norm_nonneg _)) (sum_le_sum fun j _ =>
      lin_sum_le (u:=fun n => ‖(F j).value n - (G j).value n‖) (ha j) (h' j)
        (fun _ _ => norm_nonneg _))

/-- All sites are estimated by prefix sums up to the common bound Cx. -/
theorem repaired_cost (h₀ : 0 < a₀) (ha : ∀ j, 0 < a j)
    (hc : 2*(a₀:ℝ)+b₀.natAbs+1 ≤ C)
    (hc' : ∀ j, 2*(a j:ℝ)+(b j).natAbs+1 ≤ C)
    (hx : C ≤ x) (hi : InScale x I) (hw : Weight M w)
    (hy : C*x ≤ Y) (hε : 0 ≤ ε) (hσ : DilationBudget σ D Y ε)
    (hF : ∀ j, DilationBudget (F j) E Y ε) :
    ‖anchoredSum a₀ b₀ a b σ.value (fun j => (F j).value) w I -
      anchoredSum a₀ b₀ a b (repaired σ D).value (fun j => (repaired (F j) E).value) w I‖ ≤
        ((s:ℝ)+1)*C*ε*x := by
  have hp : 0 < C := by linarith only [hc,Nat.cast_nonneg (α:=ℝ) a₀, Nat.cast_nonneg (α:=ℝ) b₀.natAbs]
  have hu : 0 < x := hp.trans_le hx
  have hn := Nat.floor_mono hy
  have hle := mul_le_mul_of_nonneg_right (Nat.floor_le
    (mul_nonneg hp.le hu.le)) hε
  refine (anchored_change (σ:=σ) (τ:=repaired σ D) (F:=F) (G:=fun j => repaired (F j) E)
    h₀ ha hw (lin_range h₀ hc hx hi)
    (fun j => lin_range (ha j) (hc' j) hx hi)).trans ?_
  have hb (j) := ((hF j).prefix hn).trans hle
  refine (add_le_add ((hσ.prefix hn).trans hle)
    (sum_le_sum (s:=univ) fun j _ => hb j)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem common_range (a₀ : ℕ) (b₀ : ℤ) (a : Fin s → ℕ) (b : Fin s → ℤ) :
    ∃ C : ℝ, 0 < C ∧ 2*(a₀:ℝ)+b₀.natAbs+1 ≤ C ∧
    ∀ j, 2*(a j:ℝ)+(b j).natAbs+1 ≤ C := by
  obtain ⟨C,h,h₀,h'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_ge_atTop (2*(a₀:ℝ)+b₀.natAbs+1)).and
      (eventually_all.mpr fun j => eventually_ge_atTop (2*(a j:ℝ)+(b j).natAbs+1)))).exists
  exact ⟨C,h,h₀,h'⟩

end
end AffineElliott
end
