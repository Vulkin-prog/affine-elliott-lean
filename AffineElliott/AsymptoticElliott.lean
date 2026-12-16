module

public import AffineElliott.Inverse

/-! # Uniformity with distinct prime and frequency cutoffs -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}

/-- The prime cutoff stays at X while the height can be as large as
A times X to the power k−1. The lower threshold for X is independent of A. -/
theorem varying_cutoff (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ᶠ X : ℝ in atTop, ∀ A : ℝ, A₀ ≤ A →
      ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ),
      (∀ j, MultiplicativeDisk (f j)) → Weight M w →
      (∃ j, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ A → ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        |t| ≤ A*X^(k-1) → A ≤ √(distSq (f j) (twist χ t) X)) →
      ‖partialSum (entry a b f w) ⌊X⌋₊‖ ≤ η*X := by
  obtain ⟨K,hK,h⟩ := prefix_capture ha (inverse_at hGRH ha hM one_pos le_rfl) hη 2
  refine ⟨K+1,by linarith,?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually h,eventually_ge_atTop 2]
    with X hn hx A hA f w hf hw hj
  let N := ⌊X⌋₊
  have h₁ : (2:ℝ) ≤ N := by
    exact_mod_cast (show 2 ≤ N by exact Nat.le_floor (by simpa))
  have h₂ : X ≤ (N:ℝ)^2 := by
    nlinarith [show X < N+1 by exact Nat.lt_floor_add_one X]
  have h₃ : (N:ℝ) ≤ X := Nat.floor_le (by linarith)
  by_contra! hlarge
  obtain ⟨j,hj⟩ := hj
  have hl := lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₃ hη.le) hlarge
  obtain ⟨t,ht,hc⟩ := hn f w hf hw hl j
  obtain ⟨q,hq,hq',χ,_,hd⟩ := hc X h₂
  have h₄ : |t| ≤ A*X^(k-1) :=
    ht.trans (mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) h₃ _)
      (by positivity) (by linarith))
  have h₅ := (hj q hq (by linarith) χ t h₄).trans (Real.sqrt_le_sqrt hd)
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ K)]

/-- The asymptotic Elliott assertion in Klurman–Mangerel–Teräväinen,
Conjecture 2.12, also allowing positive slopes and a periodic weight.
Here both the prime cutoff X and the threshold A are quantified after A₀. -/
theorem asymptotic_elliott (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A X : ℝ, A₀ ≤ A → A ≤ X →
      ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ),
      (∀ j, MultiplicativeDisk (f j)) → Weight M w →
      (∃ j, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ A → ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        |t| ≤ A*X^(k-1) → A ≤ √(distSq (f j) (twist χ t) X)) →
      ‖partialSum (entry a b f w) ⌊X⌋₊ / (X:ℂ)‖ ≤ η := by
  obtain ⟨K,hK,h⟩ := varying_cutoff hGRH ha hM hη
  obtain ⟨Y,hY⟩ := eventually_atTop.mp h
  refine ⟨max K Y,hK.trans (le_max_left ..),?_⟩
  intro A X hA hX f w hf hw hj
  have h₁ := (le_max_left ..).trans hA
  have h₂ := (le_max_right ..).trans (hA.trans hX)
  have hx : 0 < X := by linarith
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,div_le_iff₀ hx]
  exact hY X h₂ A h₁ f w hf hw hj

end
end AffineElliott
end
