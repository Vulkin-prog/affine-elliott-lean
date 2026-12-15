module

public import AffineElliott.Height

/-! # Total normalized frequency moments and uniform height bounds -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k : ℕ} {v t : Fin k → ℝ} {x X A R : ℝ}

def shiftRadius (v : Fin k → ℝ) : ℝ := 1 + ∑ i, |v i|

theorem shiftRadius_ge (v : Fin k → ℝ) : 1 ≤ shiftRadius v :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)

theorem shiftRadius_bound (v : Fin k → ℝ) (i : Fin k) : |v i| ≤ shiftRadius v :=
  (single_le_sum (f:=fun j => |v j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem shiftRadius_half (h : 2*shiftRadius v ≤ X) (hx : X ≤ x) (i : Fin k) :
    |v i / x| ≤ 1/2 := by
  have hp : 0 < x := by linarith [shiftRadius_ge v]
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith [shiftRadius_bound v i]

theorem translate_pos (h : 2*shiftRadius v ≤ X) (hx : X ≤ x) (i : Fin k) :
    0 < x+v i := by
  linarith [shiftRadius_ge v,(abs_le.mp (shiftRadius_bound v i)).1]

def momentSize (v t : Fin k → ℝ) (X : ℝ) := ∑ l : Fin k, |moment v t l|/X^l.val

theorem momentSize_nonneg (v t : Fin k → ℝ) (hx : 0 ≤ X) : 0 ≤ momentSize v t X :=
  sum_nonneg fun _ _ => by positivity

theorem momentSize_bound (v t : Fin k → ℝ) (hx : 0 < X) (l : Fin k) :
    |moment v t l| / X^l.val ≤ momentSize v t X :=
  single_le_sum (f:=fun j : Fin k => |moment v t j| / X^j.val)
    (fun _ _ => by positivity) (mem_univ l)

theorem momentSize_resonance (v t : Fin k → ℝ) (hx : 0 < X) :
    Resonance v t X (momentSize v t X) :=
  fun l => (div_le_iff₀ (by positivity)).mp (momentSize_bound v t hx l)

theorem resonance_size (hx : 0 < X) (h : momentSize v t X ≤ R) : Resonance v t X R := by
  intro l
  exact (div_le_iff₀ (by positivity)).mp ((momentSize_bound v t hx l).trans h)

theorem sized_heights (hv : Function.Injective v) (hx : 1 ≤ X) (t : Fin k → ℝ)
    (i : Fin k) : |t i| ≤ amplification v * momentSize v t X * X^(k-1) :=
  height_bound hv hx (momentSize_nonneg _ _ (zero_le_one.trans hx))
    (momentSize_resonance _ _ (zero_lt_one.trans_le hx)) i

def momentWeight (v : Fin k → ℝ) := ∑ l : Fin k, ∑ i, |v i ^ l.val|

theorem momentSize_box (v : Fin k → ℝ) (hx : 1 ≤ X) (ht : ∀ i, |t i| ≤ X^A) :
    momentSize v t X ≤ momentWeight v * X^A := by
  rw [momentSize,momentWeight,sum_mul]
  refine sum_le_sum fun l _ => ?_
  apply (div_le_self (abs_nonneg _) (one_le_pow₀ hx)).trans
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ht i) (abs_nonneg _)

theorem momentSize_eventually (v : Fin k → ℝ) (A : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ t : Fin k → ℝ, (∀ i, |t i| ≤ X^A) → momentSize v t X ≤ X^(A+1) := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (momentWeight v)] with X hx he t ht
  rw [rpow_add (zero_lt_one.trans_le hx),rpow_one,mul_comm]
  exact (momentSize_box v hx ht).trans (mul_le_mul_of_nonneg_right he
    (rpow_nonneg (zero_le_one.trans hx) _))

end
end AffineElliott
end
