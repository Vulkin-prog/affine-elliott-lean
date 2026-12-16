module

public import AffineElliott.KernelReturn
public import AffineElliott.FixedProgression
public import AffineElliott.SelectAxis

/-! # Inductive reduction to a proper rational kernel -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Slicing
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open Chowla.StepDrop Chowla.Subdirect BCHCoordinates.Frame LastBlock PowerPhase
open scoped TensorProduct BigOperators
variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d} {w : Fin d → ℕ} {H p : ℝ}
variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {T : D.Niltest wt}

namespace Axis.Model
open NilpotentLieBCHGroup
variable {A : Axis D w T.orbit H p} (M : A.Model)

def stepRate (s d : ℕ) (C : ℝ) := liftRate s d * (C * sampleCost s d)

theorem stepRate_one {C : ℝ} (hc : 1 ≤ C) (s d : ℕ) : 1 ≤ stepRate s d C :=
  one_le_mul_of_one_le_of_one_le (liftRate_one s d)
    (one_le_mul_of_one_le_of_one_le hc (by linarith [select_ge s,sample_ge s d]))

include M in
theorem reduce {C : ℝ} (hs : 2 ≤ s) (hc : 1 ≤ C)
    (ih : Progress s (finrank ℚ A.K) C)
    {N : ℕ} (hp : 1 ≤ p) (hT : T.ComplexityLE p)
    (hH : exp (stepRate s d C*p) ≤ H)
    (hN : exp (-p)*H ≤ N) (hN' : (N:ℝ) ≤ exp p*H) (hb : Bias D T 0 1 N p) :
    Conclusion D T H (stepRate s d C*p) := by
  obtain ⟨τ,hadd,hsmul,ht2,_⟩ :=
    exists_realification_topology_of_grid M.E.basis M.E.lattice M.E.grid M.E.grid_pos M.E.outer_grid
  let r := sampleCost s d*p
  have hp' := zero_le_one.trans hp
  have hsc : selectCost s*p ≤ r := mul_le_mul_of_nonneg_right (sample_ge s d) hp'
  have hr : 9*p ≤ r := (mul_le_mul_of_nonneg_right (select_ge s) hp').trans hsc
  have hpr : p ≤ r := by linarith
  have hcr : r ≤ C*r := le_mul_of_one_le_left (hp'.trans hpr) hc
  have hcg : C*r ≤ stepRate s d C*p := by
    rw [stepRate,mul_assoc,mul_assoc]
    exact le_mul_of_one_le_left (hp'.trans (hpr.trans hcr)) (liftRate_one s d)
  have hH' := (exp_pos _).trans_le hH
  have hHr := (exp_le_exp.mpr hcg).trans hH
  have hHr' := (exp_le_exp.mpr (hsc.trans hcr)).trans hHr
  obtain ⟨a,n,ha,hn,hn',hf⟩ := A.frozen_mean hp hT hHr' hN hN' hb
  obtain ⟨S,hS,hreal⟩ := M.sample hp hT hH' ha
  have hb' : Bias M.E S a A.period n r := by
    unfold Bias
    simp only [M.sample_eval (by omega : 1 ≤ s) hreal]
    exact (exp_le_exp.mpr (by linarith)).trans hf
  have hu := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hpr) hH'.le
  have hin := ih M.E M.weights M.layers S a A.period n r H (hp.trans hpr) hS hHr
    (by rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)];exact ha.trans hu) A.period_pos
    ((A.period_bound hT.1).trans (exp_le_exp.mpr (by linarith)))
    ((mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hsc)) hH'.le).trans hn)
    (hn'.trans hu) hb'
  rw [stepRate,mul_assoc,mul_assoc]
  exact M.rebuild hs hp hH' hT (hr.trans hcr) hreal hin

end Axis.Model
end Slicing

end
end AffineElliott
end
