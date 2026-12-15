module

public import AffineElliott.SampleMass

/-! # Transfer of exceptional divisor counts without independence between the forms -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {s C Q N l r : ℕ} {U V : ℝ} {A : Finset ℕ} {h : Fin s → ℤ}

/-- An indicator, evaluated on a single marked integer. -/
def lost (A : Finset ℕ) (U V : ℝ) (m : ℕ) : ℝ :=
  if admissibleCount A U V m then 0 else 1

def lossBudget (A : Finset ℕ) (C Q N : ℕ) (U V : ℝ) :=
  ∑ m ∈ Ioc 0 (sampleCap C Q * N), atypical A U V m

theorem lost_nonneg (A : Finset ℕ) (U V : ℝ) (m : ℕ) : 0 ≤ lost A U V m := by
  unfold lost
  split <;> simp

theorem lost_sum (A : Finset ℕ) (U V : ℝ) (m : ℕ) :
    (∑ d ∈ A, if d ∣ m then lost A U V m else 0) = atypical A U V m := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,← multiplicity_card]
  unfold lost admissibleCount atypical
  split <;> simp

theorem loss_one_site (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    (u : ℕ → ℕ) (hu : ∀ n ∈ Ioc l r, 1 ≤ u n ∧ u n ≤ C*N)
    (hi : ∀ n ∈ Ioc l r, ∀ m ∈ Ioc l r, u n = u m → n = m) (U V : ℝ) :
    ∑ d ∈ A, ∑ n ∈ Ioc l r, lost A U V (d * u n) ≤ lossBudget A C Q N U V := by
  unfold lossBudget
  simp_rw [← lost_sum]
  rw [sum_comm (s:=Ioc _ _)]
  apply sum_le_sum
  intro d hd
  have hd' := hQ.trans_le (hA d hd).1
  refine sum_pull_le (fun n => d*u n) _ (fun m => ?_) ?_ ?_ ?_
  · split
    · exact lost_nonneg _ _ _ _
    · exact le_rfl
  · intro n hn _
    obtain ⟨h₁,h₂⟩ := hu n hn
    have he : d * u n ≤ 2*Q*(C*N) := Nat.mul_le_mul (hA d hd).2.le h₂
    refine mem_Ioc.mpr ⟨Nat.mul_pos hd' h₁,he.trans ?_⟩
    rw [show 2*Q*(C*N) = sampleWidth C Q*N by unfold sampleWidth; ring]
    exact Nat.mul_le_mul_right N (Nat.mul_le_mul_right Q (by omega))
  · exact fun n hn _ m hm h => hi n hn m hm (Nat.eq_of_mul_eq_mul_left hd' h)
  · intro n _ _
    simp

theorem loss_point {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1)
    (h : Fin s → ℤ) (A : Finset ℕ) (U V : ℝ) (d n : ℕ) :
    ‖g n - (if fullCount h A U V d n then g n else 0)‖ ≤
      lost A U V (d*n) + ∑ j, lost A U V (d * translateN (h j) n) := by
  have h₀ := lost_nonneg A U V (d*n)
  have hs : ∀ j ∈ (univ : Finset (Fin s)), 0 ≤ lost A U V (d * translateN (h j) n) :=
    fun _ _ => lost_nonneg _ _ _ _
  split
  · rw [sub_self,norm_zero]
    exact add_nonneg h₀ (sum_nonneg hs)
  next he =>
    rw [sub_zero]
    apply (hg n).trans
    by_cases hc : admissibleCount A U V (d*n)
    · obtain ⟨j,hj⟩ := not_forall.mp (fun hy => he ⟨hc,hy⟩)
      have hh := single_le_sum hs (mem_univ j)
      have hh' : lost A U V (d * translateN (h j) n) = 1 := ite_eq_right hj
      exact (hh'.symm.le.trans hh).trans (le_add_of_nonneg_left h₀)
    · exact (show (1:ℝ) ≤ lost A U V (d*n) by simp [lost,hc]).trans
        (le_add_of_nonneg_right (sum_nonneg hs))

/-- At each site each dilation gives an injection. A union bound costs
only the number of forms. There is no coprimality requirement. -/
theorem discarded (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    (hr : SampleRange h C N l r) (U V : ℝ) {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖(#A:ℂ) * (∑ n ∈ Ioc l r, g n) - retained h A U V l r g‖ ≤
      (s+1:ℝ) * lossBudget A C Q N U V := by
  rw [← nsmul_eq_mul,← sum_const,retained,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  have he := norm_sum_le_of_le A fun d _ => norm_sum_le_of_le (Ioc l r)
    fun n _ => loss_point hg h A U V d n
  refine he.trans ?_
  simp_rw [sum_add_distrib]
  have h₀ := loss_one_site hQ hA (fun n => n) (fun n hn => (hr n hn).1)
    (fun _ _ _ _ he => he) U V
  rw [add_mul,one_mul,add_comm ((s:ℝ) * _)]
  refine add_le_add h₀ ?_
  simp_rw [sum_comm (s:=Ioc _ _) (t:=univ)]
  rw [sum_comm]
  have ht := sum_le_card_nsmul (univ : Finset (Fin s))
    (fun j => ∑ d ∈ A, ∑ n ∈ Ioc l r, lost A U V (d * translateN (h j) n))
    (lossBudget A C Q N U V) (fun j _ => loss_one_site hQ hA (translateN (h j))
      (fun n hn => (hr n hn).2 j) (fun n hn _ _ he => translateN_inj ((hr n hn).2 j).1 he) U V)
  simpa [nsmul_eq_mul] using ht

end
end AffineElliott
end
