module

public import AffineElliott.FrameDichotomy

/-! # Round the slow error along a nonzero integral pivot -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Slicing
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open Chowla.StepDrop Chowla.Subdirect BCHCoordinates.Frame LastBlock PowerPhase
open scoped TensorProduct BigOperators
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d} {w : Fin d → ℕ} {H p : ℝ}

def mult (s : ℕ) := s.factorial^(s+1)
def liftCost (s : ℕ) := mult s + loss s (s+1) + s + 2

theorem mult_pos (s : ℕ) : 0 < mult s := pow_pos (Nat.factorial_pos _) _

theorem recenter {a b : ℝ} {N j : ℕ} (hp : 1 ≤ p) (hH : 0 < H)
    (hn : exp (-p)*H ≤ N) (hj : j ≤ s) (hb : 0 ≤ b)
    (ha : (N:ℝ)^j * b ≤ (loss s (s+1):ℝ) * exp p)
    (_hc : 0 ≤ a) (hac : a ≤ b) :
    a * H^j ≤ exp ((liftCost s:ℝ)*p) := by
  have hp' := zero_le_one.trans hp
  have hN : H ≤ exp p * N := by
    have h := mul_le_mul_of_nonneg_left hn (exp_pos p).le
    rwa [←mul_assoc,←exp_add,add_neg_cancel,exp_zero,one_mul] at h
  have hx : 1 ≤ exp p := one_le_exp hp'
  have hU : (loss s (s+1):ℝ) ≤ exp ((loss s (s+1):ℝ)*p) := Height.bound hp le_rfl
  calc
    _ ≤ b * (exp p * N)^j := by gcongr
    _ = (exp p)^j * ((N:ℝ)^j*b) := by rw [mul_pow]; ring
    _ ≤ (exp p)^s * (exp ((loss s (s+1):ℝ)*p) * exp p) :=
      mul_le_mul (pow_le_pow_right₀ hx hj)
        (ha.trans (mul_le_mul_of_nonneg_right hU (exp_pos _).le))
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← exp_natCast_mul,← exp_add,← exp_add,exp_le_exp]
      unfold liftCost
      push_cast
      linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (mult s)) hp']

theorem scaled_norm (z : ℤ) (hz : z ≠ 0) (x : ℝ) :
    ‖((((mult s * z.natAbs:ℕ):ℝ) * (x / (z:ℝ)) : ℝ) : CircleOne)‖ =
      ‖mult s • (x : CircleOne)‖ := by
  rw [←AddCircle.coe_nsmul,nsmul_eq_mul,Nat.cast_mul,←Int.cast_natCast z.natAbs,
    Int.natCast_natAbs,Int.cast_abs]
  have h : (z:ℝ) ≠ 0 := by exact_mod_cast hz
  rcases lt_or_gt_of_ne h with h'|h'
  · rw [abs_of_neg h',show (mult s:ℝ) * -(z:ℝ) * (x / z) = -((mult s:ℝ)*x) by
      field_simp,AddCircle.coe_neg,norm_neg]
  · rw [abs_of_pos h',show (mult s:ℝ) * (z:ℝ) * (x / z) = (mult s:ℝ)*x by field_simp]

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {T : D.Niltest wt}

theorem approx_coordinate {χ : L →ₗ[ℚ] ℚ} {N : ℕ}
    (hp : 1 ≤ p) (hH : 0 < H) (hn : exp (-p)*H ≤ N)
    (hs : AddCircle.smoothnessNorm s N (phase (powerRow T χ 1)) ≤ exp p)
    {z : ℤ} (hz : z ≠ 0) (j : ℕ) (hj : j ≤ s) :
    let m := mult s * z.natAbs
    let x := realForm χ (term T.orbit j) / (z:ℝ)
    |x - (round ((m:ℝ)*x):ℝ) / m| * H^j ≤ exp ((liftCost s:ℝ)*p) := by
  have hm : 1 ≤ mult s * z.natAbs := Nat.mul_pos (mult_pos s) (Int.natAbs_pos.mpr hz)
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (fun h => by
    rw [h,Nat.cast_zero] at hn; exact (not_lt_of_ge hn) (by positivity))
  have hv := back_substitution hN (one_le_exp (zero_le_one.trans hp)) hs
    (s+1) ⟨j,by omega⟩ (by simp)
  simp only [powerRow,Nat.cast_one,one_pow,one_mul] at hv
  apply recenter hp hH hn hj (norm_nonneg _) hv (abs_nonneg _)
  rw [←show mult s = s.factorial^(s+1) from rfl,← scaled_norm z hz,AddCircle.norm_eq,inv_one,one_mul,mul_one]
  let m := mult s * z.natAbs
  let x := realForm χ (term T.orbit j) / (z:ℝ)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmp : 0 < (m:ℝ) := zero_lt_one.trans_le hm'
  change |x - (round ((m:ℝ)*x):ℝ) / m| ≤ |(m:ℝ)*x - (round ((m:ℝ)*x):ℝ)|
  have he : x - (round ((m:ℝ)*x):ℝ) / m =
      ((m:ℝ)*x - (round ((m:ℝ)*x):ℝ)) / m := by rw [sub_div,mul_div_cancel_left₀ _ hmp.ne']
  rw [he,abs_div,abs_of_pos hmp]
  exact div_le_self (abs_nonneg _) hm'

end Slicing

end
end AffineElliott
end
