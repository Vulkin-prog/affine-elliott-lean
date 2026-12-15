module

public import AffineElliott.PrimeSelections

/-! # Three simultaneous large primes with four prescribed Liouville signs -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH

def fourSlope (_ : Fin 4) : ℕ := 3

def fourOffset (j : Fin 4) : ℤ := j.val

theorem four_forms : Forms fourSlope fourOffset := by
  refine ⟨by decide,fun _ => by norm_num [fourSlope],?_⟩
  intro i j h
  simp only [beta, fourOffset, fourSlope, Int.cast_natCast] at h
  apply Fin.ext
  exact_mod_cast (div_left_inj₀ (by norm_num : ((3:ℕ):ℝ) ≠ 0)).mp h

theorem four_lin (j : Fin 4) (n : ℕ) : lin (fourSlope j) (fourOffset j) n = 3*n+j.val := by
  unfold lin fourSlope fourOffset
  rw [← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast]

def fourSelection (θ : Fin 3 → ℝ) (σ : Fin 4 → Bool) (n : ℕ) :=
  (∀ i : Fin 3,
    let m := 3*n+(i.val+1)
    (m:ℝ)^(θ i) < plusPrime m) ∧
  ∀ j : Fin 4, liou (3*n+j.val) = (signReal (σ j):ℂ)

theorem four_selection_iff (θ : Fin 3 → ℝ) (σ : Fin 4 → Bool) {n : ℕ} (hn : 0 < n) :
    primeSelection fourSlope fourOffset (Fin.cons 0 θ) σ n ↔ fourSelection θ σ n := by
  simp only [primeSelection, fourSelection, four_lin, forall_and]
  apply and_congr_left
  intro _
  rw [Fin.forall_fin_succ, Fin.cons_zero, Fin.val_zero, add_zero, Real.rpow_zero]
  have h : (1:ℝ) < plusPrime (3*n) := by
    exact_mod_cast (plusPrime_prime (show 1 < 3*n by omega)).1.one_lt
  simp only [h,true_and,Fin.cons_succ,Fin.val_succ]

/-- Equation (four) with independent thresholds. The signs are recorded in order from
3n through 3n+3. The three prime conditions start at 3n+1. -/
theorem four_signs (hGRH : DirichletLNonvanishingRightOfHalf)
    {I : ℝ → Finset ℕ} (hi : FullIntervals I) {θ : Fin 3 → ℝ}
    (hθ : ∀ i, 0 < θ i) (σ : Fin 4 → Bool) :
    Tendsto (fun X => (((I X).filter (fourSelection θ σ)).card:ℝ) / (I X).card)
      atTop (𝓝 ((∏ i, (1-dickman (1/θ i))) / 16)) := by
  have ht := selection_density hGRH four_forms (show 0 < 1 by decide) hi (Fin.cons 0 θ) σ
  have he (J : Finset ℕ) : dyadClass J 1 0 = J := by ext; simp [dyadClass,Nat.mod_one]
  have hp : (∏ j : Fin 4, largeProbability ((Fin.cons 0 θ : Fin 4 → ℝ) j)) =
      ∏ i, (1-dickman (1/θ i)) := by
    rw [Fin.prod_univ_succ]
    simp [largeProbability,fun i => not_le.mpr (hθ i)]
  simp only [he,hp,show (2:ℝ)^4=16 by norm_num] at ht
  refine ht.congr' ?_
  filter_upwards [hi, eventually_ge_atTop (1:ℝ)] with X hI hx
  have h : ((I X).filter (primeSelection fourSlope fourOffset (Fin.cons 0 θ) σ)) =
      (I X).filter (fourSelection θ σ) := by
    refine filter_congr fun n hn => four_selection_iff _ _ ?_
    exact_mod_cast hx.trans (hI.1 _ hn).1
  rw [h]

theorem four_square_root (hGRH : DirichletLNonvanishingRightOfHalf)
    {I : ℝ → Finset ℕ} (hi : FullIntervals I) (σ : Fin 4 → Bool) :
    Tendsto (fun X => (((I X).filter (fourSelection (fun _ => 1/2) σ)).card:ℝ) / (I X).card)
      atTop (𝓝 ((log 2)^3 / 16)) := by
  have h := four_signs hGRH hi (θ:=fun _ => 1/2) (fun _ => by norm_num) σ
  have e : 1-dickman (1/(1/2)) = log 2 := by
    rw [dickman_first (by norm_num) (by norm_num)]
    norm_num
  simpa only [e,prod_const, card_univ, Fintype.card_fin] using h

end
end AffineElliott
end
