module

public import AffineElliott.WeakCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # A terminating series for the left logarithmic derivative -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace BCHCoordinates
open OAI.Erdos3 Module LieModule
open scoped TensorProduct
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

variable [LieAlgebra ℝ L] {ι : Type*} [Fintype ι] (e : Basis ι ℝ L)

def repeatedRight (x : L) : ℕ → L → L
  | 0 => id
  | n+1 => fun v => ⁅repeatedRight x n v,x⁆

def primitive (k : ℕ) (t : ℝ) := t^(k+1)/((k+1).factorial:ℝ)

@[simp] theorem primitive_zero (t : ℝ) : primitive 0 t = t := by simp [primitive]

theorem primitive_deriv (k : ℕ) (t : ℝ) :
    HasDerivAt (primitive (k+1)) (primitive k t) t := by
  have h := (hasDerivAt_pow (k+1+1) t).div_const (((k+1+1).factorial:ℕ):ℝ)
  have he : (((k+1+1:ℕ):ℝ) * t^(k+1+1-1) / ((k+1+1).factorial:ℝ)) =
      primitive k t := by
    rw [Nat.factorial_succ (k+1),Nat.cast_mul,Nat.succ_sub_one]
    unfold primitive
    field_simp
  rw [he] at h
  exact h

theorem derivative_equality {f g v : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (v t) t)
    (hg : ∀ t, HasDerivAt g (v t) t) (h : f 0 = g 0) (t : ℝ) : f t = g t := by
  have hz (x : ℝ) : HasDerivAt (fun y => f y - g y) 0 x := by
    have hx := (hf x).sub (hg x)
    rw [sub_self] at hx
    exact hx
  have hh := is_const_of_deriv_eq_zero (fun z => (hz z).differentiableAt)
    (fun z => (hz z).deriv) t 0
  exact sub_eq_zero.mp (hh.trans (sub_eq_zero.mpr h))

include e in
theorem speed_expansion (hs : 2 ≤ s) (hn : lowerCentralSeries ℚ L L s = ⊥)
    (x y : L) (n : ℕ) (φ : L →ₗ[ℝ] ℝ) (hφ : ∀ z, φ (repeatedRight x n z) = 0)
    (t : ℝ) :
    φ (speed s x y t) = ∑ k ∈ range n, primitive k t * φ (repeatedRight x k y) := by
  induction n generalizing φ t with
  | zero =>
    rw [range_zero,sum_empty]; exact hφ _
  | succ n ih =>
    let ψ : L →ₗ[ℝ] ℝ := φ.comp (-(LieAlgebra.ad ℝ L x))
    have hψ (z : L) : ψ z = φ ⁅z,x⁆ := by
      change φ (-⁅x,z⁆) = _
      rw [lie_skew z x]
    have hih := ih ψ (fun z => (hψ _).trans (hφ z))
    let g (u : ℝ) := (∑ k ∈ range n, primitive (k+1) u * ψ (repeatedRight x k y)) +
      u * φ y
    have he (u : ℝ) :
        (∑ k ∈ range (n+1), primitive k u * φ (repeatedRight x k y)) = g u := by
      rw [sum_range_succ']
      simp only [g,repeatedRight,primitive_zero,id_eq,hψ]
    rw [he]
    apply derivative_equality (fun z => speed_derivative e hs hn x y z φ) _ _ t
    · intro u
      rw [show y - ⁅x,speed s x y u⁆ = ⁅speed s x y u,x⁆ + y by
        rw [←lie_skew (speed s x y u) x]; abel,map_add,←hψ,hih]
      have h₁ : HasDerivAt (fun t => ∑ k ∈ range n,
          primitive (k+1) t * ψ (repeatedRight x k y))
          (∑ k ∈ range n, primitive k u * ψ (repeatedRight x k y)) u :=
        HasDerivAt.fun_sum fun k _ => (primitive_deriv k u).mul_const _
      have h₂ : HasDerivAt (fun t => t * φ y) (φ y) u := by
        simpa using (hasDerivAt_id' u).mul_const (φ y)
      exact h₁.add h₂
    · simp [speed_zero hn,g,primitive]

end BCHCoordinates

end
end AffineElliott
end
