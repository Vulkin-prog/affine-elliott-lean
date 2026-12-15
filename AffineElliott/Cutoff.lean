module

public import AffineElliott.PrimeBudget

/-! # Uniform transfer of the prime cutoff and bounded conductors -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


theorem phase_norm {n : ℕ} (hn : 0<n) (t : ℝ) : ‖(n:ℂ)^((t:ℂ)*Complex.I)‖ = 1 := by
  have h := Complex.norm_cpow_eq_rpow_re_of_pos (show (0:ℝ)<n by exact_mod_cast hn) ((t:ℂ)*Complex.I)
  simpa using h

/-- The conductor may divide n. In this case the twisted value can vanish. -/
theorem twist_norm {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {n : ℕ} (hn : 0<n) :
    ‖twist χ t n‖ ≤ 1 := by
  rw [twist,norm_mul,phase_norm hn,mul_one]
  exact χ.norm_le_one _

theorem summand_budget {f : ℕ → ℂ} (hf : MultiplicativeDisk f)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {p : ℕ} (hp : p.Prime) :
    0 ≤ 1-(f p * conj (twist χ t p)).re ∧ 1-(f p * conj (twist χ t p)).re ≤ 2 := by
  have hw := Complex.abs_re_le_norm (f p * conj (twist χ t p))
  rw [norm_mul, RCLike.norm_conj] at hw
  have hh := hw.trans (mul_le_of_le_one_right (norm_nonneg _) (twist_norm χ t hp.pos))
  obtain ⟨l,r⟩ := abs_le.mp (hh.trans (hf.2.1 p hp.pos))
  constructor <;> linarith

theorem distance_mono {f : ℕ → ℂ} (hf : MultiplicativeDisk f)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {Y Z : ℝ} (h : Y≤Z) :
    distSq f (twist χ t) Y ≤ distSq f (twist χ t) Z :=
  sum_le_sum_of_subset_of_nonneg (primes_mono h) fun _ hp _ =>
    div_nonneg (summand_budget hf χ t (mem_filter.mp hp).2).1 (Nat.cast_nonneg _)

/-- Finite cap on the increase of the squared distance. The estimate
is uniform even in the function, character, frequency and conductor. -/
theorem raise_cutoff {f : ℕ → ℂ} (hf : MultiplicativeDisk f)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {Y Z : ℝ} {d : ℕ}
    (hy : 1<Y) (h : Z≤Y^d) : distSq f (twist χ t) Z ≤ distSq f (twist χ t) Y + 4*d := by
  rcases le_total Z Y with h₁|h₁
  · exact (distance_mono hf χ t h₁).trans (le_add_of_nonneg_right (by positivity))
  rw [add_comm,← sub_le_iff_le_add,distSq,distSq,← sum_sdiff_eq_sub (primes_mono h₁)]
  calc
    _ ≤ ∑ p ∈ primes Z \ primes Y, 2*((1:ℝ)/p) := by
      refine sum_le_sum fun p hp => ?_
      rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right
        (summand_budget hf χ t (mem_filter.mp (mem_sdiff.mp hp).1).2).2 (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      linarith [reciprocal_budget hy h₁ h]

theorem close_move {f : ℕ → ℂ} (hf : MultiplicativeDisk f) {Y Z K t : ℝ} {d : ℕ}
    (hy : 1<Y) (h : Z ≤ Y^d) (hc : Close f Y K t) : Close f Z (K+4*d) t := by
  obtain ⟨q,hq,hk,χ,hχ,hf'⟩ := hc
  exact ⟨q,hq,hk.trans (le_add_of_nonneg_right (by positivity)),χ,hχ,
    (raise_cutoff hf χ t hy h).trans (add_le_add_left hf' _)⟩

/-- A fixed strongly aperiodic input defeats every bounded range of
moduli simultaneously. No uniform divergence rate in the character is assumed. -/
theorem strong_uniform {f : ℕ → ℂ} (hs : Strong f) (A C : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℕ, 0<q → (q:ℝ) ≤ A →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ T → C < distSq f (twist χ t) T := by
  let R := Icc 1 ⌊A⌋₊
  have h : ∀ᶠ T : ℝ in atTop, ∀ q ∈ R,
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ T → C < distSq f (twist χ t) T := by
    apply (Finset.eventually_all R).mpr
    intro q hq
    have hp : 0<q := (mem_Icc.mp hq).1
    let _ : NeZero q := ⟨hp.ne'⟩
    apply Filter.eventually_all.mpr
    intro χ
    exact hs q hp χ C
  exact h.mono fun _ ht q hq ha => ht q (mem_Icc.mpr ⟨hq,Nat.le_floor ha⟩)

theorem strong_excludes {f : ℕ → ℂ} (hs : Strong f) (C : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, |t| ≤ T → ¬Close f T C t := by
  filter_upwards [strong_uniform hs C C] with T h t ht
  rintro ⟨q,hq,hk,χ,_,hu⟩
  exact not_lt_of_ge hu (h _ hq hk χ t ht)

end
end AffineElliott
end
