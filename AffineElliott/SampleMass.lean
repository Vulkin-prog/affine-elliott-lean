module

public import AffineElliott.Extraction

/-! # Mass of the query list and the usable letters -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {s C Q N l r : ℕ} {U V : ℝ} {A : Finset ℕ} {h : Fin s → ℤ}

/-- Sum a nonnegative function along an injection on the support. -/
theorem sum_pull_le {S T : Finset ℕ} (u : ℕ → ℕ)
    (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) {f : ℕ → ℝ}
    (h₁ : ∀ x ∈ S, f x ≠ 0 → u x ∈ T) (h₂ : ∀ x ∈ S, f x ≠ 0 →
      ∀ y ∈ S, u x = u y → x = y) (hf : ∀ x ∈ S, f x ≠ 0 → f x ≤ g (u x)) :
    ∑ x ∈ S, f x ≤ ∑ n ∈ T, g n := by
  let D := S.filter (fun x => f x ≠ 0)
  have hi : Set.InjOn u (D:Set ℕ) := by
    intro x hx y hy hxy
    obtain ⟨hs,hz⟩ := mem_filter.mp hx
    exact h₂ x hs hz y (mem_filter.mp hy).1 hxy
  have ht : D.image u ⊆ T := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    exact h₁ x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  calc
    _ = ∑ x ∈ D, f x := by
      symm
      apply sum_subset (filter_subset _ _)
      intro x hx h
      by_contra he
      exact h (mem_filter.mpr ⟨hx,he⟩)
    _ ≤ ∑ x ∈ D, g (u x) :=
      sum_le_sum fun x hx => hf x (mem_filter.mp hx).1 (mem_filter.mp hx).2
    _ = ∑ n ∈ D.image u, g n := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => hg i)

theorem sample_reach (C Q : ℕ) (hN : 1 ≤ N) :
    sampleWidth C Q * N + radius C Q ≤ sampleCap C Q * N := by
  have he : sampleCap C Q = sampleWidth C Q + radius C Q := by
    unfold sampleCap sampleWidth radius
    ring
  rw [he,add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hN) _

/-- Sum of multiplicities over an envelope of all positions. -/
def sampleMass (A : Finset ℕ) (C Q N : ℕ) :=
  ∑ n ∈ Ioc 0 (sampleCap C Q * N), multiplicityAt A n

theorem sampleMass_nonneg (A : Finset ℕ) (C Q N : ℕ) : 0 ≤ sampleMass A C Q N :=
  sum_nonneg (fun n _ => multiplicity_nonneg A n)

theorem query_mass (hN : 1 ≤ N) (A : Finset ℕ) (C Q l r : ℕ) (U V : ℝ) :
    ∑ x ∈ Ioc 0 (sampleWidth C Q * N), ∑ i ∈ range Q, (#(queries A U V l r x i):ℝ) ≤
      Q * sampleMass A C Q N := by
  rw [sum_comm]
  suffices ∀ i ∈ range Q, ∑ x ∈ Ioc 0 (sampleWidth C Q * N),
      (#(queries A U V l r x i):ℝ) ≤ sampleMass A C Q N by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ this
  intro i hi
  apply sum_pull_le (·+i) (multiplicityAt A) (multiplicity_nonneg A)
  · intro x hx _
    have hi' := mem_range.mp hi
    have hq : Q ≤ radius C Q := Nat.le_mul_of_pos_left _ (by omega)
    have hl := sample_reach C Q hN
    rw [mem_Ioc] at hx ⊢
    omega
  · exact fun _ _ _ _ _ he => Nat.add_right_cancel he
  · exact fun _ _ _ => query_size _ _ _ _ _ _ _

theorem one_letter_mass (hN : 1 ≤ N) (hU : 0 < U) (A : Finset ℕ) (V : ℝ)
    {F : Fin s → ℕ → ℂ} (hF : ∀ j n, ‖F j n‖ ≤ 1) (p : Letter s C Q) :
    U * (∑ x ∈ Ioc 0 (sampleWidth C Q * N), ‖letters A U V F x p‖) ≤ sampleMass A C Q N := by
  have he (x : ℕ) (hx : U * ‖letters A U V F x p‖ ≠ 0) :
      0 < translateN p.2.val x ∧ admissibleCount A U V (translateN p.2.val x) := by
    by_contra h
    simp [letters,h] at hx
  rw [mul_sum]
  apply sum_pull_le (translateN p.2.val) (multiplicityAt A) (multiplicity_nonneg A)
  · intro x hx hx'
    apply mem_Ioc.mpr
    refine ⟨(he x hx').1,?_⟩
    have hp := (mem_Icc.mp p.2.property).2
    have hl := sample_reach C Q hN
    have hx₁ := (mem_Ioc.mp hx).2
    unfold translateN
    omega
  · exact fun x _ hx _ _ h => translateN_inj (he x hx).1 h
  · intro x _ hx
    exact (mul_le_of_le_one_right hU.le (letters_bound A U V hF x p)).trans (he x hx).2.1

theorem letters_mass (hN : 1 ≤ N) (hQ : 0 < Q) (hU : 0 < U) (A : Finset ℕ) (C : ℕ)
    (V : ℝ) {F : Fin s → ℕ → ℂ} (hF : ∀ j n, ‖F j n‖ ≤ 1) :
    ∑ x ∈ Ioc 0 (sampleWidth C Q * N), ∑ p : Letter s C Q, ‖letters A U V F x p‖ ≤
      (s:ℝ)*(4*C+3)*Q * (sampleMass A C Q N / U) := by
  rw [sum_comm]
  have ht := sum_le_card_nsmul (univ : Finset (Letter s C Q))
    (fun p => ∑ x ∈ Ioc 0 (sampleWidth C Q * N), ‖letters A U V F x p‖)
    (sampleMass A C Q N / U) (fun p _ => (le_div_iff₀' hU).mpr (one_letter_mass hN hU A V hF p))
  rw [nsmul_eq_mul,card_univ] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast letter_count s C hQ)
    (div_nonneg (sampleMass_nonneg _ _ _ _) hU.le))

end
end AffineElliott
end
