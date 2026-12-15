module

public import AffineElliott.SmallGap
public import AffineElliott.TameLog
public import Mathlib.LinearAlgebra.Lagrange

/-! # Exact moment cancellation and the height obstruction -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH

variable {k d H : ℕ} {v : Fin k → ℝ} {η T X : ℝ}

def sharpWeight (v : Fin k → ℝ) (j : Fin k) :=
  (∏ i ∈ univ.erase j, (v j - v i))⁻¹

theorem sharpWeight_ne (hv : Function.Injective v) (j : Fin k) :
    sharpWeight v j ≠ 0 :=
  inv_ne_zero (prod_ne_zero_iff.mpr fun _ hi =>
    sub_ne_zero.mpr (hv.ne (mem_erase.mp hi).1.symm))

theorem sharp_moments (hv : Function.Injective v) (l : Fin k) :
    moment v (sharpWeight v) l = if k-1 = l.val then 1 else 0 := by
  have e := Lagrange.coeff_eq_sum (s:=univ) hv.injOn (P:=Polynomial.X^l.val)
    (by simp [l.isLt])
  simpa [moment,sharpWeight,Polynomial.coeff_X_pow,div_eq_mul_inv] using e.symm

def sharpTwists (v : Fin k → ℝ) (η T : ℝ) (j : Fin k) := η * sharpWeight v j * T

theorem sharp_size (hk : 0 < k) (hv : Function.Injective v) (hη : 0 ≤ η) (hT : 0 ≤ T)
    (X : ℝ) : momentSize v (sharpTwists v η T) X = η*T/X^(k-1) := by
  have e (l : Fin k) : moment v (sharpTwists v η T) l =
      (if k-1 = l.val then 1 else 0) * (η*T) := by
    rw [← sharp_moments hv l,moment,moment,sum_mul]
    exact sum_congr rfl fun j _ => by unfold sharpTwists; ring
  unfold momentSize
  rw [sum_eq_single (⟨k-1,by omega⟩ : Fin k)]
  · rw [e,ite_eq_left rfl,one_mul,abs_of_nonneg (mul_nonneg hη hT)]
  · intro l _ hl
    rw [e,ite_eq_right (fun he => hl (Fin.ext he.symm)),zero_mul,abs_zero,zero_div]
  · simp

def localHeight (k r : ℕ) (X : ℝ) (H : ℕ) := X^(k-1)*(X/H)^r

theorem sharp_frequency (hk : 0 < k) (hv : Function.Injective v) (hη : 0 ≤ η)
    (hx : 0 < X) (hH : 0 < H) (r : ℕ) :
    localFrequency v (sharpTwists v η (localHeight k r X H)) X H r = η := by
  rw [localFrequency,sharp_size hk hv hη (by unfold localHeight; positivity)]
  unfold localHeight
  simp only [div_pow]
  field_simp

theorem localHeight_box (k r : ℕ) (hx : 1 ≤ X) (hH : 0 < H) (hh : (H:ℝ) ≤ 2*X) :
    (1/2:ℝ)^r ≤ localHeight k r X H ∧ localHeight k r X H ≤ X^(k-1+r) := by
  have hr : (1:ℝ) ≤ H := by exact_mod_cast hH
  have h₁ : (1:ℝ)/2 ≤ X/H := by rw [le_div_iff₀ (by linarith : (0:ℝ) < H)]; linarith
  have h₂ := div_le_self (by linarith : 0 ≤ X) hr
  unfold localHeight
  rw [pow_add]
  constructor
  · exact (pow_le_pow_left₀ (by norm_num) h₁ _).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hx))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity)

/-- Every coordinate separately resists approximation below a positive
fraction of the target scale. The bounds are uniform over all scales
between a positive constant and a fixed power of X. -/
theorem sharp_separation (hGRH : DirichletLNonvanishingRightOfHalf)
    (hv : Function.Injective v) (hη : 0 < η) {ρ : ℝ} (hρ : 0 < ρ) (D : ℕ)
    (B : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ j : Fin k, ∀ T : ℝ, ρ ≤ T → T ≤ X^D →
      ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X^(D+1) →
      ∀ (χ : DirichletCharacter ℂ q) (s : ℝ), 2*|s| ≤ |sharpTwists v η T j| →
        B < distSq (arch (sharpTwists v η T j)) (twist χ s) X := by
  apply eventually_all.mpr
  intro j
  let c := |η * sharpWeight v j|
  have hc : 0 < c := abs_pos.mpr (mul_ne_zero hη.ne' (sharpWeight_ne hv j))
  filter_upwards [eventually_ge_atTop c,fixed_gap hGRH (show 0 < c*ρ/2 by positivity)
    (D+1) B] with X hx h
  intro T ht ht' q _ hq χ s hs
  have htp := hρ.trans_le ht
  have e : |sharpTwists v η T j| = c*T := by
    rw [sharpTwists,abs_mul,abs_of_pos htp]
  have hu : |sharpTwists v η T j| ≤ X^(D+1) := by
    rw [e,pow_succ']
    exact mul_le_mul hx ht' htp.le (hc.le.trans hx)
  refine h q hq χ _ s hu (by linarith [abs_nonneg s]) ?_
  have hlow := mul_le_mul_of_nonneg_left ht hc.le
  have hw := abs_sub_abs_le_abs_sub (sharpTwists v η T j) s
  linarith

end
end AffineElliott
end
