/- Modified for complex arrays and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.Levels.Marks
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # The exact harmonic recurrence for ordered prime products

Harmonic sums are over the naturals. Division by zero contributes zero,
so the effective domain is precisely the positive integers.
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
set_option linter.concreteInstances false

@[expose] public section
noncomputable section
open Function

namespace Chowla.Levels

open scoped ComplexConjugate


/-- Real part of the harmonic pairing for complex sequences. -/
def pairing (f a : ℕ → ℂ) : ℝ :=
  ∑' n : ℕ, (f n * conj (a n)).re / (n : ℝ)

namespace Band

/-- Weighted lowering includes the conjugate phase at each prime. -/
def U [σ₀ : Signal] (P : Finset ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ P, weight P p • (conj (rot p) • a (p*n))

theorem U_eq [σ₀ : Signal] (P : Finset ℕ) (a : ℕ → ℂ) (n : ℕ) :
    U P a n = ∑ p ∈ P, weight P p • (conj (rot p) • a (p*n)) := rfl

theorem finite_U [σ₀ : Signal] {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {a : ℕ → ℂ} (ha : HasFiniteSupport a) : HasFiniteSupport (U P a) := by
  refine Set.Finite.subset
    (P.finite_toSet.biUnion (fun p h => ha.fun_comp_of_injective
      (show Injective (fun n : ℕ => p*n) from fun _ _ e => Nat.mul_left_cancel (hp p h).pos e)))
    ?_
  intro n hn
  by_contra h
  apply hn
  refine Finset.sum_eq_zero fun p hmem => ?_
  have hz : a (p*n) = 0 := by
    by_contra hne
    exact h (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hmem, hne⟩⟩)
  rw [hz, smul_zero, smul_zero]


theorem summable_pairing (f : ℕ → ℂ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) :
    Summable fun n : ℕ => (f n * conj (a n)).re / (n : ℝ) := by
  apply summable_of_hasFiniteSupport
  refine Set.Finite.subset ha fun n hn => ?_
  intro hz
  exact hn (by simp [hz])

end Band

namespace Harmonic
open Band

/-- Harmonic complex inner product, linear in the first entry. -/
def ip (a b : ℕ → ℂ) : ℂ := ∑' n : ℕ, a n * conj (b n) / (n:ℂ)


theorem re_ip_real (f : ℕ → ℂ) {b : ℕ → ℂ} (hb : HasFiniteSupport b) :
    (ip f b).re = pairing f b := by
  classical
  let S := (show (support b).Finite from hb).toFinset
  have hs (n : ℕ) (hn : n ∉ S) : b n = 0 := by simpa [S] using hn
  rw [ip, tsum_eq_sum (s := S) (fun n hn => by simp [hs n hn]),
    Complex.re_sum, pairing, tsum_eq_sum (s := S) (fun n hn => by simp [hs n hn])]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]

/-- The operator adjoint to lowering in harmonic weights. -/
def transport [σ₀ : Signal] (P : Finset ℕ) (f : (ℕ → ℂ)) (n : ℕ) : ℂ :=
  ∑ p ∈ P, if p ∣ n then rot p * (mass P:ℂ)⁻¹ * f (n/p) else 0

private theorem transport_term [σ₀ : Signal] (P : Finset ℕ) {p : ℕ} (hp : 0 < p) (f a : (ℕ → ℂ)) :
    (∑' n : ℕ, (if p ∣ n then rot p * (mass P:ℂ)⁻¹ * f (n/p) else 0) *
      conj (a n) / (n:ℂ)) =
      ∑' n : ℕ, f n * conj (weight P p • (conj (rot p) • a (p*n))) / (n:ℂ) := by
  let g (n : ℕ) := (if p ∣ n then rot p * (mass P:ℂ)⁻¹ * f (n/p) else 0) *
    conj (a n) / (n:ℂ)
  have hinj : Injective (fun m : ℕ => p*m) := fun _ _ e => Nat.mul_left_cancel hp e
  have hs : support g ⊆ Set.range (fun m : ℕ => p*m) := by
    intro n hn
    by_cases hd : p ∣ n
    · obtain ⟨m,rfl⟩ := hd
      exact ⟨m,rfl⟩
    · exact (hn (by simp [g,hd])).elim
  rw [← hinj.tsum_eq hs]
  refine tsum_congr fun n => ?_
  simp only [g,dvd_mul_right,↓reduceIte,Nat.mul_div_cancel_left n hp,Nat.cast_mul,
    Complex.real_smul,smul_eq_mul,map_mul,starRingEnd_self_apply,Complex.conj_ofReal,weight,div_eq_mul_inv,mul_inv_rev]
  push_cast
  ring

theorem ip_summable (f : (ℕ → ℂ)) {a : (ℕ → ℂ)} (ha : HasFiniteSupport a) :
    Summable fun n : ℕ => f n * conj (a n) / (n:ℂ) := by
  apply summable_of_hasFiniteSupport
  refine Set.Finite.subset ha fun n hn => ?_
  intro hz
  exact hn (by simp [hz])

variable {P Q : Finset ℕ} {a f : (ℕ → ℂ)}

theorem ip_transport [σ₀ : Signal] (hp : ∀ p ∈ P, Nat.Prime p) (ha : HasFiniteSupport a) :
    ip (transport P f) a = ip f (U P a) := by
  let g (p n : ℕ) := if p ∣ n then rot p * (mass P:ℂ)⁻¹ * f (n/p) else 0
  have hl (p : ℕ) (_ : p ∈ P) :
      Summable fun n : ℕ => g p n * conj (a n) / (n:ℂ) := ip_summable (g p) ha
  have hr (p : ℕ) (hmem : p ∈ P) :
      Summable fun n : ℕ => f n * conj (weight P p • (conj (rot p) • a (p*n))) / (n:ℂ) := by
    have hinj : Injective (fun n : ℕ => p*n) := fun _ _ e => Nat.mul_left_cancel (hp p hmem).pos e
    have hfin : HasFiniteSupport fun n : ℕ => weight P p • (conj (rot p) • a (p*n)) :=
      HasFiniteSupport.smul_right (fun _ => weight P p)
        (HasFiniteSupport.smul_right (fun _ => conj (rot p)) (ha.fun_comp_of_injective hinj))
    exact ip_summable f hfin
  calc
    _ = ∑' n : ℕ, ∑ p ∈ P, g p n * conj (a n) / (n:ℂ) := by
      refine tsum_congr fun n => ?_
      simp only [g,transport,Finset.sum_mul,Finset.sum_div]
    _ = ∑ p ∈ P, ∑' n : ℕ, g p n * conj (a n) / (n:ℂ) :=
      Summable.tsum_finsetSum hl
    _ = ∑ p ∈ P, ∑' n : ℕ, f n * conj (weight P p • (conj (rot p) • a (p*n))) / (n:ℂ) :=
      Finset.sum_congr rfl fun p hm => transport_term P (hp p hm).pos f a
    _ = ∑' n : ℕ, ∑ p ∈ P, f n * conj (weight P p • (conj (rot p) • a (p*n))) / (n:ℂ) :=
      (Summable.tsum_finsetSum hr).symm
    _ = _ := by
      refine tsum_congr fun n => ?_
      simp only [U,map_sum,Finset.mul_sum,Finset.sum_div]

/-- Full complex version of the exact ordered-prime recurrence. -/
theorem ip_recurrence [σ₀ : Signal] (hact : Acts P) (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hd : Disjoint P Q) (j : ℕ) (ha : HasFiniteSupport a) :
    ip (fun n => (F P (mark Q) (j+1) n : ℂ)) a =
      ip (fun n => (F P (mark Q) j n : ℂ)) (U P a) := by
  rw [← ip_transport hp ha]
  congr 1
  funext n
  exact F_succ hact hp (fun _ hm => mark_mul hp hq hd hm) j n

end Harmonic

open Harmonic in
theorem Band.recurrence [σ₀ : Signal] {P Q : Finset ℕ} (hact : Acts P) (hp : ∀ p ∈ P, Nat.Prime p)
    (hq : ∀ q ∈ Q, Nat.Prime q) (hd : Disjoint P Q)
    (j : ℕ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) :
    pairing (F P (mark Q) (j+1)) a = pairing (F P (mark Q) j) (U P a) := by
  rw [← re_ip_real _ ha, ← re_ip_real _ (finite_U hp ha), ip_recurrence hact hp hq hd j ha]

end Chowla.Levels
