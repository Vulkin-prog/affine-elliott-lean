module

public import AffineElliott.LocalConductor

/-! # From local lower bounds to bounded global conductors -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {δ : ℝ}

/-- At each relevant prime assume a local product mean with the actual
prime-power levels and the required lower bound. Its other data may depend
freely on p. Only a character of maximal level needs to be primitive. -/
def LocalLower (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (δ : ℝ) (q : Fin k → ℕ) :=
  ∀ p : ℕ, p.Prime → ∀ j : Fin k, 0 < (q j).factorization p →
    (∀ i, (q i).factorization p ≤ (q j).factorization p) →
    ∃ (χ : ∀ i, DirichletCharacter ℂ (p^(q i).factorization p)) (ξ : Fin k → ℂ) (w : ℕ → ℂ),
      (χ j).IsPrimitive ∧ (∀ i, ‖ξ i‖ = 1) ∧ Weight M w ∧
      δ ≤ ‖finiteMean a b M (p^(q j).factorization p) w (fun i => localValue p (χ i) (ξ i))‖

/-- Lemma 5.1. In fact each conductor divides a single fixed integer.
For residue constraints the period at p divides M. -/
theorem all_conductors (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hδ : 0 < δ) :
    ∃ T : ℕ, 0 < T ∧ ∀ q : Fin k → ℕ, (∀ i, 0 < q i) →
    LocalLower a b M δ q → ∀ i, q i ∣ T ∧ q i ≤ T := by
  obtain ⟨C,h⟩ := local_conductor hGRH ha hM hδ
  refine ⟨C.factorial,Nat.factorial_pos _,?_⟩
  intro q hq hl i
  suffices hd : q i ∣ C.factorial from ⟨hd,Nat.le_of_dvd (Nat.factorial_pos _) hd⟩
  rw [← Nat.factorization_prime_le_iff_dvd (hq i).ne' (Nat.factorial_pos _).ne']
  intro p hp
  by_cases e : (q i).factorization p = 0
  · rw [e]; exact Nat.zero_le _
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun l => (q l).factorization p) ⟨i,mem_univ i⟩
  have ht (l : Fin k) := hj l (mem_univ l)
  have he := lt_of_lt_of_le (Nat.pos_of_ne_zero e) (ht i)
  obtain ⟨χ,ξ,w,hχ,hξ,hw,hd⟩ := hl p hp j he ht
  have hn := h p hp _ he (fun i => p^(q i).factorization p) χ ξ
    (fun l => pow_dvd_pow p (ht l)) hξ j rfl hχ w hw hd
  exact (ht i).trans ((hp.pow_dvd_iff_le_factorization (Nat.factorial_pos _).ne').mp
    (Nat.dvd_factorial (pow_pos hp.pos _) hn))

end
end AffineElliott
end
