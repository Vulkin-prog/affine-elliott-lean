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
theorem varying_primitive (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ᶠ X : ℝ in atTop, ∀ A : ℝ, A₀ ≤ A →
      ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ),
      (∀ j, MultiplicativeDisk (f j)) → Weight M w →
      (∃ j, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ A → ∀ χ : DirichletCharacter ℂ q,
        χ.IsPrimitive → ∀ t : ℝ,
        |t| ≤ A*X^(k-1) → A ≤ distSq (f j) (twist χ t) X) →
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
  obtain ⟨q,hq,hq',χ,hprim,hd⟩ := hc X h₂
  have h₄ : |t| ≤ A*X^(k-1) :=
    ht.trans (mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) h₃ _)
      (by positivity) (by linarith))
  exact (not_le_of_gt (show K < A by linarith)) ((hj q hq (by linarith) χ hprim t h₄).trans hd)

/-- The same cutoff with a lower bound on the distance itself. -/
theorem varying_cutoff (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ᶠ X : ℝ in atTop, ∀ A : ℝ, A₀ ≤ A →
      ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ),
      (∀ j, MultiplicativeDisk (f j)) → Weight M w →
      (∃ j, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ A → ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        |t| ≤ A*X^(k-1) → A ≤ √(distSq (f j) (twist χ t) X)) →
      ‖partialSum (entry a b f w) ⌊X⌋₊‖ ≤ η*X := by
  obtain ⟨K,hK,h⟩ := varying_primitive hGRH ha hM hη
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with X hX A hA f w hf hw hj
  obtain ⟨j,hj⟩ := hj
  refine hX A hA f w hf hw ⟨j, fun q hq hq' χ _ t ht => ?_⟩
  have hpos : 1 ≤ A := by linarith
  have h₁ := hj q hq hq' χ t ht
  have h₂ := (Real.le_sqrt' (by linarith : 0 < A)).mp h₁
  nlinarith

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

/-- Conjecture 2.12 in the notation of Klurman–Mangerel–Teräväinen.
Use an infimum in the distance, take the first function as the
distinguished one and allow zero among the distinct natural shifts. -/
theorem kmt_elliott (hGRH : DirichletLNonvanishingRightOfHalf)
    (hk : 0 < k) {h : Fin k → ℕ} (hh : Function.Injective h)
    {η : ℝ} (hη : 0 < η) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A X : ℝ, A₀ ≤ A → A ≤ X →
      ∀ f : Fin k → ℕ → ℂ, (∀ j, MultiplicativeDisk (f j)) →
      (∀ q : ℕ, 0 < q → (q:ℝ) ≤ A → ∀ χ : DirichletCharacter ℂ q,
        A ≤ sInf ((fun t : ℝ => √(distSq (f ⟨0,hk⟩) (twist χ t) X)) ''
          {t : ℝ | |t| ≤ A*X^(k-1)})) →
      ‖(∑ n ∈ Icc 1 ⌊X⌋₊, ∏ i, f i (n+h i)) / (X:ℂ)‖ ≤ η := by
  have ha : Forms (fun _ => 1) (fun i => (h i:ℤ)) := by
    refine ⟨hk, fun _ => one_pos, ?_⟩
    intro i l he
    exact hh (by simpa [beta] using he)
  obtain ⟨K,hK,h₁⟩ := asymptotic_elliott hGRH ha (M:=1) one_pos hη
  refine ⟨K,hK,?_⟩
  intro A X hA hX f hf hfar
  have hw : Weight 1 (fun _ => 1) := ⟨fun _ => rfl,fun _ => by simp⟩
  have eq : (∑ n ∈ Icc 1 ⌊X⌋₊, ∏ i, f i (n+h i)) =
      partialSum (entry (fun _ => 1) (fun i => (h i:ℤ)) f (fun _ => 1)) ⌊X⌋₊ := by
    apply sum_congr rfl
    intro n hn
    rw [entry,one_mul]
    refine prod_congr rfl fun i _ => ?_
    have hn' : 0 < n := (mem_Icc.mp hn).1
    have heq : lin 1 (h i) n = n + h i := by unfold lin; omega
    rw [heq,positivePart,ite_eq_right (by omega)]
  rw [eq]
  refine h₁ A X hA hX f _ hf hw ⟨⟨0,hk⟩,fun q hq hq' χ t ht => ?_⟩
  refine (hfar q hq hq' χ).trans (csInf_le ?_ ⟨t,ht,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨t,_,rfl⟩
  exact sqrt_nonneg _

end
end AffineElliott
end
