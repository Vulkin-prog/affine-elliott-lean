/- Modified for complex arrays and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring

/-! # Ordered prime marks for §A.17

Each tuple has ordered coordinates, repetitions allowed. Removing one
coordinate from the product divisor gives exactly the same mark of
one lower order at the divided argument. No prime-power terms are lost.
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
set_option linter.concreteInstances false

@[expose] public section
noncomputable section

namespace Chowla

/-- One fixed array at the current outer scale. No dilation law outside a
specified finite set of primes is assumed. -/
class Signal where
  value : ℕ → ℂ
  phase : ℕ → ℂ
  bound (n : ℕ) : ‖value n‖ ≤ 1
  unit (p : ℕ) : ‖phase p‖ = 1

variable [σ₀ : Signal]

/-- The array on positive integers, extended by zero at zero. -/
def signalAt (n : ℕ) : ℂ := if n = 0 then 0 else Signal.value n

/-- The multiplier on the upper row. -/
abbrev rot (p : ℕ) : ℂ := Signal.phase p

@[simp] theorem norm_rot (p : ℕ) : ‖rot p‖ = 1 := Signal.unit p

theorem signalAt_bound (n : ℕ) : ‖signalAt n‖ ≤ 1 := by
  unfold signalAt
  split
  · simp
  · exact Signal.bound n

/-- The set of labels for which an exact phase identity is available. -/
def Acts (P : Finset ℕ) : Prop := ∀ p ∈ P, ∀ n, signalAt (p*n) = rot p * signalAt n

end Chowla

namespace Chowla.Levels.Band


/-- Reciprocal mass of the prime band. -/
def mass (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1 / (p : ℝ)

/-- Weight used in the lowering operator. -/
def weight (P : Finset ℕ) (p : ℕ) : ℝ := 1 / ((p : ℝ) * mass P)

/-- Normalized count of prime divisors from a single set. -/
def mark (P : Finset ℕ) (n : ℕ) : ℝ :=
  (mass P)⁻¹ * ∑ p ∈ P, if p ∣ n then (1:ℝ) else 0

/-- Real-valued count of ordered tuples whose product divides n.
The summation type includes all maps from Fin j into the band. -/
def count (P : Finset ℕ) (j n : ℕ) : ℝ :=
  ∑ v : Fin j → ↥P, if (∏ i, (v i : ℕ)) ∣ n then (1:ℝ) else 0

def ν (P : Finset ℕ) (j n : ℕ) : ℝ := (mass P)⁻¹ ^ j * count P j n

/-- In the application W is the single mark of the second prime range. -/
def F [σ₀ : Signal] (P : Finset ℕ) (W : ℕ → ℝ) (j n : ℕ) : ℂ := signalAt n * W n * ν P j n

theorem mass_pos {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) :
    0 < mass P := by
  refine Finset.sum_pos (fun p h => ?_) hP
  exact one_div_pos.mpr (by exact_mod_cast (hp p h).pos)

theorem weight_nonneg (P : Finset ℕ) (p : ℕ) : 0 ≤ weight P p := by
  have hm : 0 ≤ mass P := Finset.sum_nonneg fun i _ => by positivity
  unfold weight
  positivity

theorem sum_weight {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) :
    ∑ p ∈ P, weight P p = 1 := by
  simp only [weight, div_mul_eq_div_div, ← Finset.sum_div]
  exact div_self (mass_pos hp hP).ne'

@[simp] theorem count_zero (P : Finset ℕ) (n : ℕ) : count P 0 n = 1 := by
  simp [count]

@[simp] theorem nu_zero (P : Finset ℕ) (n : ℕ) : ν P 0 n = 1 := by simp [ν]

@[simp] theorem F_zero [σ₀ : Signal] (P : Finset ℕ) (W : ℕ → ℝ) (n : ℕ) :
    F P W 0 n = signalAt n * W n := by simp [F]

/-- Isolate the first prime. This also covers p dividing the remaining product. -/
theorem count_succ {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (j n : ℕ) :
    count P (j+1) n = ∑ p ∈ P, if p ∣ n then count P j (n / p) else 0 := by
  rw [count, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j+1) => ↥P)),
    Fintype.sum_prod_type]
  conv_rhs => rw [← Finset.sum_attach, Finset.attach_eq_univ]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hpos := (hp p.val p.property).pos
  simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  by_cases hd : p.val ∣ n
  · rw [ite_eq_left hd]
    obtain ⟨m, rfl⟩ := hd
    simp only [Nat.mul_div_cancel_left m hpos, Nat.mul_dvd_mul_iff_left hpos, count]
  · rw [ite_eq_right hd]
    exact Finset.sum_eq_zero fun v _ => ite_eq_right (fun h => hd ((dvd_mul_right _ _).trans h))

theorem nu_one {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (n : ℕ) :
    ν P 1 n = mark P n := by
  rw [ν, count_succ hp]
  simp [mark]

theorem nu_succ {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (j n : ℕ) :
    ν P (j+1) n = ∑ p ∈ P, if p ∣ n then (mass P)⁻¹ * ν P j (n / p) else 0 := by
  rw [ν, count_succ hp, pow_succ', Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split <;> simp [ν, mul_assoc]

/-- The external divisor mark is unchanged on multiplication by a prime
from the disjoint internal band. -/
theorem mark_mul {P Q : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hq : ∀ q ∈ Q, Nat.Prime q) (hd : Disjoint P Q) {p : ℕ} (hmem : p ∈ P) (n : ℕ) :
    mark Q (p*n) = mark Q n := by
  unfold mark
  congr 1
  refine Finset.sum_congr rfl fun q hq' => ?_
  have hne : q ≠ p := by
    rintro rfl
    exact Finset.disjoint_left.mp hd hmem hq'
  have hc := (Nat.coprime_primes (hq q hq') (hp p hmem)).2 hne
  simp only [hc.dvd_mul_left]

/-- Exact one-step identity for the arithmetic coefficients themselves. -/
theorem F_succ [σ₀ : Signal] {P : Finset ℕ} (hact : Acts P) {W : ℕ → ℝ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hw : ∀ p ∈ P, ∀ n, W (p*n) = W n) (j n : ℕ) :
    F P W (j+1) n =
      ∑ p ∈ P, if p ∣ n then rot p * (mass P : ℂ)⁻¹ * F P W j (n / p) else 0 := by
  rw [F, nu_succ hp, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp' => ?_
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd, ite_eq_left hd]
    obtain ⟨m,rfl⟩ := hd
    rw [Nat.mul_div_cancel_left m (hp p hp').pos, hact p hp', hw p hp', F]
    push_cast
    ring
  · rw [ite_eq_right hd, ite_eq_right hd, Complex.ofReal_zero, mul_zero]

theorem F_one [σ₀ : Signal] {P : Finset ℕ} {W : ℕ → ℝ} (hp : ∀ p ∈ P, Nat.Prime p) (n : ℕ) :
    F P W 1 n = signalAt n * W n * mark P n := by rw [F, nu_one hp]

end Chowla.Levels.Band
