module

public import AffineElliott.Recombine
public import AffineElliott.Sampling

/-! # Recentering arbitrary integral shifts -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla (Signal)
variable {d C M H l r : ℕ} {b₀ : ℤ} {b : Fin d → ℤ} {X : ℕ → ℝ}
    {w : ℕ → ℕ → ℂ} {F ψ : ℕ → Fin d → ℕ → ℂ} {s : ℕ → Signal}

/-- Reindex after avoiding the finite initial segment where an argument
can be nonpositive. The formula also covers empty intervals. -/
theorem translated_sum {w : ℕ → ℂ} (hw : Weight M w)
    (hb : b₀.natAbs ≤ l) (f : ℕ → ℂ) (G : Fin d → ℕ → ℂ) (b : Fin d → ℤ) :
    (∑ x ∈ Ioc (translateN b₀ l) (translateN b₀ r),
      shiftEntry (fun j => b j-b₀) f G (progressionWeight 1 b₀ M w) x) =
    ∑ n ∈ Ioc l r, w n * f (translateN b₀ n) * ∏ j, G j (translateN (b j) n) := by
  symm
  refine sum_bij (fun n _ => translateN b₀ n) ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem_Ioc] at hn ⊢
    unfold translateN
    omega
  · intro i hi j hj he
    rw [mem_Ioc] at hi hj
    unfold translateN at he
    omega
  · intro x hx
    rw [mem_Ioc] at hx
    refine ⟨translateN (-b₀) x,mem_Ioc.mpr ?_,?_⟩ <;> unfold translateN at * <;> omega
  · intro n hn
    have hp : 0 < lin 1 b₀ n := by
      rw [mem_Ioc] at hn
      simp only [lin,Nat.cast_one,one_mul]
      omega
    have hv : progressionWeight 1 b₀ M w (translateN b₀ n) = w n := by
      simpa only [lin,Nat.cast_one,one_mul,translateN] using progression_value one_pos hw hp
    rw [shiftEntry,hv]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    rw [mem_Ioc] at hn
    congr 1
    unfold translateN
    omega

theorem translated_range (hX : Tendsto X atTop atTop) {L R : ℕ → ℕ}
    (hb₀ : b₀.natAbs ≤ H) (hb : ∀ j, (b j).natAbs ≤ H)
    (hl : ∀ i, H ≤ L i) (v : ℝ) (hv : 0 < v) (hr : ∀ i, R i ≤ ⌊v*X i⌋₊) :
    ∃ C : ℕ, (∀ j, (b j-b₀).natAbs ≤ C) ∧
      ∀ᶠ i in atTop, SampleRange (fun j => b j-b₀) C ⌊X i⌋₊
        (translateN b₀ (L i)) (translateN b₀ (R i)) := by
  refine ⟨⌈2*v⌉₊ + 3*H,fun j => by have := hb j; omega,?_⟩
  filter_upwards [hX.eventually_ge_atTop 2] with i hi x hx
  have h₁ : 1 ≤ ⌊X i⌋₊ := Nat.floor_pos.mpr (by linarith)
  have h₂ : X i ≤ 2*⌊X i⌋₊ := by linarith [Nat.lt_floor_add_one (X i)]
  have h₃ : R i ≤ ⌈2*v⌉₊ * ⌊X i⌋₊ := by
    have h₄ : (R i:ℝ) ≤ v * X i := (Nat.cast_le.mpr (hr i)).trans
      (Nat.floor_le (mul_nonneg hv.le (by linarith)))
    have h₅ := mul_le_mul_of_nonneg_right (Nat.le_ceil (2*v)) (Nat.cast_nonneg ⌊X i⌋₊)
    have ht : (R i:ℝ) ≤ ⌈2*v⌉₊ * (⌊X i⌋₊:ℝ) := by
      linarith [mul_le_mul_of_nonneg_left h₂ hv.le]
    exact_mod_cast ht
  have h₄ := Nat.le_mul_of_pos_right (3*H) h₁
  have h₅ := hl i
  rw [mem_Ioc] at hx
  unfold translateN at hx
  rw [add_mul]
  refine ⟨by omega,fun j => ?_⟩
  have := hb j
  dsimp only [translateN]
  omega

/-- Recentering the sampling conclusion at an arbitrary shift. -/
theorem ArrayLimit.translated (hs : ArrayLimit X s)
    (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hM : 0 < M) (hw : ∀ k, Weight M (w k)) (hF : ∀ k j n, ‖F k j n‖ ≤ 1)
    (he' : ∀ j, FixedDilations (fun k => F k j) (fun k => ψ k j))
    (hn : ∀ j, b j ≠ b₀)
    {L R : ℕ → ℕ} (hb₀ : b₀.natAbs ≤ H) (hb : ∀ j, (b j).natAbs ≤ H)
    (hl : ∀ i, H ≤ L i) {v : ℝ} (hv : 0 < v) (hr : ∀ i, R i ≤ ⌊v*X i⌋₊) :
    negligible X (fun i => ∑ n ∈ Ioc (L i) (R i),
      w i n * (s i).value (translateN b₀ n) * ∏ j, F i j (translateN (b j) n)) := by
  obtain ⟨C,hC,hR⟩ := translated_range hs.large hb₀ hb hl v hv hr
  have h₁ := hs.shifted hGRH (Nat.mul_pos one_pos hM)
    (fun i => progression_weight one_pos b₀ (hw i)) hF he' (fun j => sub_ne_zero.mpr (hn j)) hC hR
  intro ε he
  filter_upwards [h₁ ε he] with i hi
  rwa [translated_sum (hw i) (hb₀.trans (hl i))] at hi

end
end AffineElliott
end
