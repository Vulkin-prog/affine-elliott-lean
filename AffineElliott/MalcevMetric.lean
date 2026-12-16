module

public import AffineElliott.MalcevLocal
public import OAI.Combinatorics.Progressions.Linear.RationalMatrixSeparation

/-! # Lipschitz control on the full quotient -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Malcev
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open BCHCoordinates QuotientGroup LastBlock
open scoped TensorProduct BigOperators
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d k : ℕ}
  {e : Basis (Fin d) ℚ L} {p : ℝ}

variable {D : RationalFilteredNilmanifold L (step k d) d}
  {F : (Fin d → ℝ) → ℂ}

namespace Standard
variable (h : Standard D)

open NilpotentLieBCHGroup
open scoped NNReal
variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

/-- A bound for the sum of the absolute values of the second-kind coordinates
on a ball measured in exponential coordinates. -/
def Localizes (d : ℕ) (A : ℝ) : Prop :=
  ∀ (c : Fin d → Fin d → Fin d → ℝ), (∀ i j r : Fin d, r ≤ max i j → c i j r = 0) →
    ∀ p δ : ℝ, 1 ≤ p → (∀ i j r, |c i j r| ≤ exp (2*p)) → 0 ≤ δ → δ ≤ 1 →
      ∀ x : Fin d → ℝ, (∀ i, |x i| ≤ δ) →
        ∑ i, |expToMalcev c x i| ≤ exp (A*p)*δ

def lipCost (k d : ℕ) (A : ℝ) := 1+A+logCost k d
variable {A : ℝ}
include h

theorem variation (hc : RationalAt D.basis p) (hp : 1 ≤ p)
    (ha : 1 ≤ A) (hl : Localizes d A)
    (hb : ∀ x, ‖F x‖ ≤ 1) (hF : IsLeftMalcevLip (coeff D.basis) (exp p) F)
    (x y : D.RealGroup) :
    letI := rightMetricSpace (hnil:=D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
    ‖F (coords D x) - F (coords D y)‖ ≤ exp (lipCost k d A*p)*dist x y := by
  let e := D.basis.baseChange ℝ
  let := rightMetricSpace (hnil:=D.filtration.realification.lowerCentralSeries_eq_bot) e
  let z := x*y⁻¹
  have hz : z*y = x := by dsimp [z];group
  have hd : dist 1 z = dist x y := by
    have he := (rightMetricSpace_isometry_mul_right e y⁻¹).dist_eq y x
    simpa only [z,mul_inv_cancel,dist_comm y x] using he
  let δ := exp (logCost k d*p)*dist 1 z
  have hδ : 0 ≤ δ := by unfold δ;positivity
  have heq : exp (lipCost k d A*p)*dist x y = exp p*(exp (A*p)*δ) := by
    unfold lipCost δ
    rw [hd,add_mul,add_mul,one_mul,exp_add,exp_add]
    ring
  rw [heq]
  by_cases hn : δ < 1
  · have hB (i j r : Fin d) : |coeff D.basis i j r| ≤ exp (2*p) := by
      exact (rationalHeightLE_ceil_exp (hc i j r)).abs_real_le.trans
        (by simpa [Height] using (Height.ceil hp))
    have hv := hl _ h.flag.strict p δ hp hB hδ hn.le _ (near_log hc hp z hn)
    have hdiff := hF (coords D z) (coords D y)
    rw [←h.mul,hz] at hdiff
    exact hdiff.trans (mul_le_mul_of_nonneg_left hv (exp_pos p).le)
  · have hp' : 2 ≤ exp p := by linarith [add_one_le_exp p]
    have ha' := one_le_exp_iff.mpr (show 0 ≤ A*p from mul_nonneg (zero_le_one.trans ha) (zero_le_one.trans hp))
    exact (norm_sub_le _ _).trans ((add_le_add (hb _) (hb _)).trans
      ((by norm_num : (1:ℝ)+1 ≤ 2).trans (hp'.trans (le_mul_of_one_le_right (exp_pos p).le
        (one_le_mul_of_one_le_of_one_le ha' (not_lt.mp hn))))))

theorem lip (hc : RationalAt D.basis p) (hp : 1 ≤ p)
    (ha : 1 ≤ A) (hl : Localizes d A) (hb : ∀ x, ‖F x‖ ≤ 1)
    (hF : IsLeftMalcevLip (coeff D.basis) (exp p) F) (hr : IsRightIntPeriodic (coeff D.basis) F) :
    letI := D.metricSpace
    LipschitzWith ⟨exp (lipCost k d A*p),(exp_pos _).le⟩ (descend D F) := by
  let e := D.basis.baseChange ℝ
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] L) := e.finiteDimensional_of_finite
  let := rightMetricSpace (hnil:=D.filtration.realification.lowerCentralSeries_eq_bot) e
  let := rightMetricSpace_isIsometricSMul (hnil:=D.filtration.realification.lowerCentralSeries_eq_bot) e
  apply rightCosetMetricSpace_lipschitz_lift D.realLattice D.realLattice_closed_discrete.1
    (descend D F)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [dist_eq_norm,h.read hr]
  exact h.variation hc hp ha hl hb hF x y

end Standard
end Malcev

end
end AffineElliott
end
