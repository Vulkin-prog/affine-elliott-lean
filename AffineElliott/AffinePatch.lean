module

public import AffineElliott.ScalePrime
public import AffineElliott.FreeDetection

/-! # Bilateral control of every moment under a change of affine parameter -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {v t : Fin k → ℝ} {X K : ℝ}

def mapCost (k : ℕ) (u w : ℝ) (K : ℝ) :=
  max (K+1) (translationCost k w * ((1+|u|)^k * K))

theorem mapCost_ge (k : ℕ) (u w : ℝ) (K : ℝ) : K+1 ≤ mapCost k u w K := le_max_left ..

theorem map_moments (ht : Resonance v t X K) (hx : 1 ≤ X) (hK : 1 ≤ K) (u w : ℝ) :
    Resonance (fun j => u * v j + w) t X (mapCost k u w K) := by
  have h₀ := zero_le_one.trans hK
  have h₁ := zero_le_one.trans hx
  have hs : Resonance (fun j => u * v j) t X ((1+|u|)^k * K) := by
    intro l
    have he : moment (fun j => u * v j) t l = u^l.val * moment v t l := by
      simp only [moment,mul_pow,mul_sum,mul_assoc]
    rw [he,abs_mul,abs_pow,mul_assoc]
    exact mul_le_mul ((pow_le_pow_left₀ (abs_nonneg u) (le_add_of_nonneg_left zero_le_one)
      l.val).trans (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) l.isLt.le))
      (ht l) (abs_nonneg _) (by positivity)
  exact (hs.translate hx (by positivity) w).enlarge h₁ (le_max_right ..)

/-- On one patch the substitution is p n = h m + r with m in the
original dyadic range. The integer h can depend on the patch. -/
structure Patch where
  p : ℕ
  h : ℕ
  r : ℕ
  prime : p.Prime
  step : 2 ≤ h
  offset : r < h

namespace Patch

variable (P : Patch)

theorem pos : 0 < P.h := lt_of_lt_of_le (by decide : 0 < 2) P.step

def slope (a : Fin k → ℕ) (j : Fin k) := a j * P.h
def shift (a : Fin k → ℕ) (b : Fin k → ℤ) (j : Fin k) := (a j:ℤ) * P.r + P.p * b j

theorem eval (a : Fin k → ℕ) (b : Fin k → ℤ) {m n : ℕ} (he : P.p*n = P.h*m+P.r)
    (j : Fin k) : lin (P.slope a j) (P.shift a b j) m = P.p * lin (a j) (b j) n := by
  have hh : (P.p:ℤ)*n = P.h*(m:ℤ)+P.r := by exact_mod_cast he
  have h₁ : (P.slope a j:ℤ)*m + P.shift a b j = (P.p:ℤ) * ((a j:ℤ)*n+b j) := by
    unfold slope shift
    push_cast
    linear_combination -(a j:ℤ) * hh
  rw [lin,lin,h₁]
  rcases le_total 0 ((a j:ℤ)*n+b j) with h|h
  · rw [Int.toNat_mul (by positivity) h,Int.toNat_natCast]
  rw [Int.toNat_of_nonpos h,Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (by positivity) h),mul_zero]

theorem forward (ha : Forms a b) :
    beta (P.slope a) (P.shift a b) =
      fun j => (P.p:ℝ) / P.h * beta a b j + P.r / (P.h:ℝ) := by
  funext j
  have hh : (P.h:ℝ) ≠ 0 := by exact_mod_cast P.pos.ne'
  have h₀ : (a j:ℝ) ≠ 0 := by exact_mod_cast (ha.2.1 j).ne'
  simp only [beta,slope,shift]
  push_cast
  field_simp
  ring

theorem backward (ha : Forms a b) :
    beta a b = fun j => (P.h:ℝ) / P.p * beta (P.slope a) (P.shift a b) j -
      P.r / (P.p:ℝ) := by
  rw [P.forward ha]
  have hh : (P.h:ℝ) ≠ 0 := by exact_mod_cast P.pos.ne'
  have hp : (P.p:ℝ) ≠ 0 := by exact_mod_cast P.prime.ne_zero
  funext j
  field_simp
  ring

theorem forms (ha : Forms a b) : Forms (P.slope a) (P.shift a b) := by
  refine ⟨ha.1,fun j => Nat.mul_pos (ha.2.1 j) P.pos,?_⟩
  intro i j hij
  apply ha.2.2
  simp only [P.backward ha,hij]

def pull (s : Fin k → GeneralSite) := fun j => expand P.prime (s j)

def cost (k : ℕ) (K : ℝ) := mapCost k ((P.p:ℝ)/P.h) (P.r/(P.h:ℝ)) K
def backCost (k : ℕ) (K : ℝ) := mapCost k ((P.h:ℝ)/P.p) (-(P.r/(P.p:ℝ))) K

theorem cost_ge (k : ℕ) (K : ℝ) : K+1 ≤ P.cost k K := le_max_left ..
theorem backCost_ge (k : ℕ) (K : ℝ) : K+1 ≤ P.backCost k K := le_max_left ..

theorem pull_fit {s : Fin k → GeneralSite} {e : Fin k → Candidate}
    (ha : Forms a b) (hx : 1 ≤ X) (hK : 1 ≤ K) (he : SystemFit (beta a b) s e X K) :
    SystemFit (beta (P.slope a) (P.shift a b)) (P.pull s) e X (P.cost k K) := by
  rw [P.forward ha]
  exact ⟨map_moments he.1 hx hK _ _,fun j =>
    (expand_fit P.prime (he.2 j)).enlarge (P.cost_ge k K)⟩

theorem push_fit {s : Fin k → GeneralSite} {e : Fin k → Candidate}
    (ha : Forms a b) (hx : 1 ≤ X) (hK : 1 ≤ K)
    (he : SystemFit (beta (P.slope a) (P.shift a b)) (P.pull s) e X K) :
    SystemFit (beta a b) s e X (P.backCost k K) := by
  rw [P.backward ha]
  simp only [sub_eq_add_neg]
  exact ⟨map_moments he.1 hx hK _ _,fun j =>
    (contract_fit P.prime (he.2 j)).enlarge (P.backCost_ge k K)⟩

end Patch

end Directions

end
end AffineElliott
end
