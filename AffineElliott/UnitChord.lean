module

public import AffineElliott.FiniteAverage

/-! # Two unit endpoints with deterministic control of both discrepancies -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {z c : ℂ}

def unitDirection (z : ℂ) := if z = 0 then 1 else z/(‖z‖:ℂ)

theorem direction_norm (z : ℂ) : ‖unitDirection z‖ = 1 := by
  by_cases h : z = 0
  · simp [unitDirection,h]
  rw [unitDirection,ite_eq_right h,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]

theorem direction_recover (z : ℂ) : unitDirection z * ‖z‖ = z := by
  by_cases h : z = 0
  · simp [h]
  rw [unitDirection,ite_eq_right h,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr h))]

def chordHeight (z : ℂ) (b : Bool) :=
  if b then Real.sqrt (1-‖z‖^2) else -Real.sqrt (1-‖z‖^2)

def unitChord (z : ℂ) (b : Bool) :=
  unitDirection z * ((‖z‖:ℂ) + (chordHeight z b:ℂ)*Complex.I)

theorem chord_height_sq (hz : ‖z‖ ≤ 1) (b : Bool) : chordHeight z b ^ 2 = 1-‖z‖^2 := by
  have h := Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg z) hz (n:=2)))
  cases b <;> simp [chordHeight,h]

theorem unitChord_norm (hz : ‖z‖ ≤ 1) (b : Bool) : ‖unitChord z b‖ = 1 := by
  rw [unitChord,norm_mul,direction_norm,one_mul]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp
  linarith [chord_height_sq hz b]

theorem unitChord_sum (z : ℂ) : unitChord z true + unitChord z false = 2*z := by
  calc
    _ = 2*(unitDirection z * ‖z‖) := by simp [unitChord,chordHeight]; ring
    _ = _ := by rw [direction_recover]

theorem unitChord_mean (z : ℂ) : finiteAvg (unitChord z) = z := by
  rw [finiteAvg,Fintype.sum_bool,Fintype.card_bool,unitChord_sum]
  push_cast
  ring

theorem unitChord_inner (z : ℂ) (b : Bool) : (unitChord z b * conj z).re = ‖z‖^2 := by
  have e : unitChord z b * conj z =
      ((‖z‖:ℂ) + (chordHeight z b:ℂ)*Complex.I) * ‖z‖ := by
    have h : unitDirection z * conj (unitDirection z) = 1 := by
      simp [Complex.mul_conj',direction_norm]
    rw [unitChord]
    nth_rw 1 [show conj z = conj (unitDirection z * ‖z‖) by rw [direction_recover]]
    rw [map_mul,Complex.conj_ofReal,mul_mul_mul_comm,h,one_mul]
  rw [e]
  simp [sq]

theorem unitChord_charge (hz : ‖z‖ ≤ 1) (hc : ‖c‖ ≤ 1) (b : Bool) :
    1 - (unitChord z b * conj c).re ≤ 2*(1-(z*conj c).re) := by
  have h : (unitChord z b * conj c).re + (unitChord z (!b) * conj c).re =
      2*(z*conj c).re := by
    have e : unitChord z b + unitChord z (!b) = 2*z := by
      cases b <;> simp only [Bool.not_false,Bool.not_true] <;>
        first | exact unitChord_sum z | rw [add_comm,unitChord_sum]
    rw [← Complex.add_re,← add_mul,e,mul_assoc]
    simp
  have he := Complex.re_le_norm (unitChord z (!b) * conj c)
  rw [norm_mul,unitChord_norm hz,one_mul,Complex.norm_conj] at he
  linarith

end
end AffineElliott
end
