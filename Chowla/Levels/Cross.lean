/- Modified for complex arrays and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.Levels.Best

/-! # Crossing the two bands through the common upper length

The ordered-prime recurrence holds for the entire complex pairing.
The underlying substitution also identifies the two doubly marked
pairings in the preceding ladder, with different lower lengths.
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
set_option linter.concreteInstances false

@[expose] public section
noncomputable section
open Function
open scoped ComplexConjugate

namespace Chowla.Levels.Harmonic

open Band

variable {P Q : Finset ℕ} {a f : Word}

/-- A single mark can be moved onto any phase-equivariant sequence. -/
theorem ip_mark [σ₀ : Signal] (hp : ∀ p ∈ P, Nat.Prime p) (ha : HasFiniteSupport a)
    (hf : ∀ p ∈ P, ∀ n, f (p*n) = rot p * f n) :
    ip (fun n => f n * (mark P n : ℂ)) a = ip f (U P a) := by
  rw [← ip_transport hp ha]
  congr 1
  funext n
  simp only [mark,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_sum,
    Finset.mul_sum,transport]
  refine Finset.sum_congr rfl fun p hm => ?_
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd,ite_eq_left hd]
    obtain ⟨m,rfl⟩ := hd
    rw [hf p hm,Nat.mul_div_cancel_left m (hp p hm).pos]
    push_cast
    ring
  · simp [hd]

/-- Different lower levels have the same doubly marked pairing. -/
theorem ip_two_marks [σ₀ : Signal] (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hd : Disjoint P Q) (ha : HasFiniteSupport a)
    (hf : ∀ p ∈ P, ∀ n, f (p*n) = rot p * f n) (hf' : ∀ q ∈ Q, ∀ n, f (q*n) = rot q * f n) :
    ip (fun n => f n * (mark Q n:ℂ)) (U P a) =
      ip (fun n => f n * (mark P n:ℂ)) (U Q a) := by
  have h₁ : ∀ p ∈ P, ∀ n, f (p*n) * (mark Q (p*n):ℂ) = rot p * (f n * mark Q n) := by
    intro p hm n
    rw [mark_mul hp hq hd hm n, hf p hm, mul_assoc]
  have h₂ : ∀ p ∈ Q, ∀ n, f (p*n) * (mark P (p*n):ℂ) = rot p * (f n * mark P n) := by
    intro p hm n
    rw [mark_mul hq hp hd.symm hm n, hf' p hm, mul_assoc]
  rw [← ip_mark hp ha h₁, ← ip_mark hq ha h₂]
  congr 1
  funext n
  ring

theorem ip_mark_diff (P : Finset ℕ) (ha : HasFiniteSupport a) :
    ip (fun n => f n * ((mark P n:ℂ)-1)) a =
      ip (fun n => f n * (mark P n:ℂ)) a - ip f a := by
  unfold ip
  rw [← (ip_summable (fun n => f n * (mark P n:ℂ)) ha).tsum_sub (ip_summable f ha)]
  refine tsum_congr fun n => ?_
  ring



/-- Geometric data for one step, allowing two different lower lengths
with the same upper length. -/
structure Edge (P : Finset ℕ) (X Y : ℝ) (h N : ℕ) (ξ : ℝ) : Prop where
  prime : ∀ p ∈ P, Nat.Prime p
  nonempty : P.Nonempty
  center_pos : 0 < X
  upper_pos : 0 < N
  width : 0 ≤ ξ
  size : ∀ p ∈ P, p*h ≤ 2*N
  range : ∀ p ∈ P, Y ≤ (p:ℝ) * X ∧ (p:ℝ) * X ≤ Y * (2:ℝ)^ξ

variable {W : Waves} {X X' Y ξ k r ε : ℝ} {h h' N : ℕ}

theorem Edge.of_band {B : ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (hne : P.Nonempty)
    (hx : 0 < X) (hh : 0 < h) (hB : 0 < B) (hY : Y = (B:ℝ)*X) (hN : N = B*h)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1)
    (hb : ∀ p ∈ P, (B:ℝ) ≤ p ∧ (p:ℝ) ≤ (B:ℝ) * (2:ℝ)^ξ) :
    Edge P X Y h N ξ where
  prime := hp
  nonempty := hne
  center_pos := hx
  upper_pos := by rw [hN]; positivity
  width := hξ
  size := by
    intro p hm
    have he : (2:ℝ)^ξ ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hξ'
    have hle := (hb p hm).2.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
    rw [mul_comm] at hle
    have hsize : p ≤ 2*B := by exact_mod_cast hle
    rw [hN,← mul_assoc]
    exact Nat.mul_le_mul_right h hsize
  range := by
    intro p hm
    rw [hY]
    exact ⟨mul_le_mul_of_nonneg_right (hb p hm).1 hx.le,
      (mul_le_mul_of_nonneg_right (hb p hm).2 hx.le).trans_eq (by ring)⟩

theorem Edge.lower [σ₀ : Signal] (H : Edge P X Y h N ξ)
    (hs : InWindow Y r a) (ha : W.Aligned N k a) :
    InWindow X (r+ξ) (U P a) ∧ W.Aligned h (3*k) (U P a) := by
  refine ⟨hs.lower H.prime H.range H.center_pos H.width, ?_⟩
  rw [← lowerAverage_band]
  exact ha.lower_three H.upper_pos (fun _ _ => weight_nonneg _ _)
    (sum_weight H.prime H.nonempty) (fun p hm => ⟨(H.prime p hm).pos,H.size p hm⟩)

/-- A single mark-removal hypothesis on the specified lower level. -/
def Removes (W : Waves) (f : Word) (P : Finset ℕ) (X : ℝ) (h : ℕ) (ε : ℝ) : Prop :=
  ∀ {a : Word} {k : ℝ}, 1 ≤ k → InWindow X 4 a → W.Aligned h k a →
    ‖ip (fun n => f n * ((mark P n:ℂ) - 1)) a‖ ≤ k * ε

/-- The matching estimate from the two cross-removals. The main terms
agree exactly. Each error costs at most three times the upper cost. -/
theorem matching [σ₀ : Signal] (H : Edge P X Y h N ξ) (H' : Edge Q X' Y h' N ξ)
    (hd : Disjoint P Q) (hf : ∀ p ∈ P, ∀ n, f (p*n) = rot p * f n)
    (hf' : ∀ q ∈ Q, ∀ n, f (q*n) = rot q * f n)
    (h₁ : Removes W f Q X h ε) (h₂ : Removes W f P X' h' ε)
    (hr : r+ξ ≤ 4) (hk : 1 ≤ k) (hs : InWindow Y r a) (ha : W.Aligned N k a) :
    ‖ip f (U P a) - ip f (U Q a)‖ ≤ 6*k*ε := by
  obtain ⟨hu,hc⟩ := H.lower hs ha
  obtain ⟨hu',hc'⟩ := H'.lower hs ha
  have hb := h₁ (by linarith : 1 ≤ 3*k) (hu.mono H.center_pos hr) hc
  have hb' := h₂ (by linarith : 1 ≤ 3*k) (hu'.mono H'.center_pos hr) hc'
  rw [ip_mark_diff Q hu.finite,ip_two_marks H.prime H'.prime hd hs.finite hf hf',
    norm_sub_rev] at hb
  rw [ip_mark_diff P hu'.finite] at hb'
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hb hb').trans_eq (by ring))

end Chowla.Levels.Harmonic
