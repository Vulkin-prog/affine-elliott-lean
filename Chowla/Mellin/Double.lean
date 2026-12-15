module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # A weighted fourth-moment bound with arbitrary phases

The prime weights disappear upon applying Cauchy–Schwarz in the two
prime indices. Squaring the resulting Gram entries makes a sharp-cutoff
estimate with a single inverse power of frequency summable.
-/

@[expose] public noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chowla.Mellin

variable {α β : Type*} (I : Finset α) (T : Finset β)
  (w : α → ℝ) (e : α → β → ℂ) (f : β → ℂ)

/-- The matrix on the prime indices before Cauchy–Schwarz. -/
def dataKernel (p q : β) : ℂ :=
  ∑ i ∈ I, (w i : ℂ) * e i p * conj (e i q)

/-- The matrix on the frequencies after Cauchy–Schwarz. -/
def waveKernel (i j : α) : ℂ :=
  ∑ p ∈ T, e i p * conj (e j p)

theorem energy_expansion :
    ((∑ i ∈ I, w i * ‖∑ p ∈ T, f p * e i p‖^2 : ℝ) : ℂ) =
      ∑ v ∈ T ×ˢ T, f v.1 * conj (f v.2) * dataKernel I w e v.1 v.2 := by
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
    ← Complex.mul_conj',map_sum,map_mul,sum_mul_sum,dataKernel]
  simp only [mul_sum]
  rw [sum_comm (s := T ×ˢ T)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_product]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

theorem kernel_identity :
    (∑ v ∈ T ×ˢ T, ‖dataKernel I w e v.1 v.2‖^2) =
      ∑ i ∈ I, ∑ j ∈ I, w i * w j * ‖waveKernel T e i j‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
    ← Complex.mul_conj',dataKernel,waveKernel,map_sum,map_mul,
    Complex.conj_ofReal,starRingEnd_self_apply,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm (s := T ×ˢ T)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := T ×ˢ T)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_product]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

/-- A finite Hilbert–Schmidt inequality. There is no separation or
spacing condition on the family of row vectors. -/
theorem weighted_gram (hf : ∀ p ∈ T, ‖f p‖ ≤ 1) :
    (∑ i ∈ I, w i * ‖∑ p ∈ T, f p * e i p‖^2)^2 ≤
      (T.card:ℝ)^2 * ∑ i ∈ I, ∑ j ∈ I, w i * w j * ‖waveKernel T e i j‖^2 := by
  let G (v : β × β) := dataKernel I w e v.1 v.2
  have h : |∑ i ∈ I, w i * ‖∑ p ∈ T, f p * e i p‖^2| ≤ ∑ v ∈ T ×ˢ T, ‖G v‖ := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,energy_expansion]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro v hv
    obtain ⟨h₁,h₂⟩ := mem_product.mp hv
    rw [norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) (hf _ h₁)).trans (hf _ h₂))
  rw [← kernel_identity,← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
  simpa [G,sq (T.card:ℝ)] using
    sum_mul_sq_le_sq_mul_sq (T ×ˢ T) (fun _ => (1:ℝ)) (fun v => ‖G v‖)

theorem scaled_gram (hf : ∀ p ∈ T, ‖f p‖ ≤ 1) (b : α → ℝ) (r : ℝ) :
    (∑ i ∈ I, (r * ‖∑ p ∈ T, f p * e i p‖ * b i)^2)^2 ≤
      (r * T.card)^2 * ∑ i ∈ I, (b i)^2 *
        ∑ j ∈ I, (b j)^2 * (r * ‖waveKernel T e i j‖)^2 := by
  have h := mul_le_mul_of_nonneg_left (weighted_gram I T (fun i => (b i)^2) e f hf)
    (sq_nonneg (r^2))
  simp only [mul_sum] at h
  convert h using 1
  · rw [← mul_pow]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end Chowla.Mellin
