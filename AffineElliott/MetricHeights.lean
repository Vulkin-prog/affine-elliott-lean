module

public import AffineElliott.LieHeights
public import Chowla.Vertical.Drop

/-! # Polynomial bounds for BCH coefficients and the local logarithm -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open OAI.Erdos3
variable {p : ℝ} {a b c d h k n r : ℕ}

open Module
variable {m l u t : ℕ}

open scoped NNReal
variable {s : ℕ}

def bracketDegree (s d a : ℕ) : ℕ :=
  (2*d^2+2)^s * (1+max (1+max (d^2) a) 2)

theorem Height.bracket (hf : Height p a h) (hp : 1 ≤ p) (hn : n ≤ d) (s : ℕ) :
    Height p (bracketDegree s d a) (lieCoordinateHeight n h s) := by
  have h₂ := Nat.pow_le_pow_left hn 2
  exact (((Height.bound hp h₂).add hf hp).add (Height.bound hp (le_refl 2)) hp).pow
    (zero_le_one.trans hp)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h₂) 2) s)

def bchDegree (s d a : ℕ) : ℕ :=
  ((bchBracketSupport s).card + 1) +
    (bchBracketSupport s).card * (bchCoefficientHeight s + bracketDegree s d a)

theorem Height.bch (hf : Height p a h) (hp : 1 ≤ p) (hn : n ≤ d) (s : ℕ) :
    Height p (bchDegree s d a) (bchCoordinateHeight s n h) :=
  (Height.bound hp le_rfl).mul
    (((Height.bound hp le_rfl).mul (hf.bracket hp hn s)).pow (zero_le_one.trans hp) le_rfl)

def boxDegree (s d a : ℕ) : ℕ :=
  (s+1)*(2*d+1)^s + bchDegree s d a + 2*d + s

def metricDegree (s d a : ℕ) : ℕ := 1+max (boxDegree s d a) 1

theorem Height.logMetric (hf : Height p a h) (hp : 1 ≤ p) (hn : n ≤ d) (s : ℕ) :
    (bchLogMetricConstant s n h 1 : ℝ) ≤ exp ((metricDegree s d a:ℝ)*p) := by
  have ht : (s+1)*(2*n+1)^s ≤ (s+1)*(2*d+1)^s := by gcongr
  have h₀ := (Height.bound hp ht).mul (hf.bch hp hn s)
  have h₁ := (h₀.mul (Height.bound hp (Nat.mul_le_mul_left 2 hn))).mul
    (Height.bound hp (le_refl s))
  have h₂ := h₁.add (Height.bound hp (le_refl 1)) hp
  change bchBoxCoordinateBound s n h 1 + 1 ≤ _
  simpa only [Height,metricDegree,boxDegree,bchBoxCoordinateBound,one_pow,mul_one,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using h₂

end LastBlock

end
end AffineElliott
end
