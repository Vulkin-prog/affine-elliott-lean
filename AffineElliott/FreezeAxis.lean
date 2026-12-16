module

public import AffineElliott.AxisPeriod
public import AffineElliott.SliceProgression

/-! # Transfer a biased interval to a single translated kernel orbit -/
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
variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {T : D.Niltest wt}

namespace Axis
open NilpotentLieBCHGroup
variable (A : Axis D w T.orbit H p)

def frozen (a : ℕ) : D.RealGroup := realBCHLine A.dir (value s (A.first (A.residue a)) a)

theorem frozen_bound (hp : 1 ≤ p) (hH : 0 < H) (hT : T.ComplexityLE p)
    {a : ℕ} (ha : (a:ℝ) ≤ exp p * H) (i : Fin d) :
    |(D.basis.baseChange ℝ).repr (A.frozen a).coord i| ≤ exp (osc s*p) := by
  rw [frozen,realBCHLine]
  change |(D.basis.baseChange ℝ).repr (_ • A.dir) i| ≤ _
  rw [A.dir_coeff]
  split
  · exact value_bound s hp hH (A.initial_cost hT.1 hp (A.residue_bound _)) ha
  · rw [abs_zero]; exact (exp_pos _).le

theorem translate_diff (T : D.Niltest wt)
    (v : ℝ ⊗[ℚ] L) (hv : coordinateL2Norm ((D.basis.baseChange ℝ).equivFun v) = 1)
    (r t : ℝ) (x : D.Space) :
    ‖T.observable ((realBCHLine v r : D.RealGroup) • x) -
      T.observable ((realBCHLine v t : D.RealGroup) • x)‖ ≤ (T.lipBound:ℝ)*|r-t| := by
  let := D.metricSpace
  rw [←dist_eq_norm]
  refine (T.lipschitz.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ T.lipBound.coe_nonneg)
  have h := centralBCHFlow_displacement (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 v (r-t) ((realBCHLine v t : D.RealGroup) • x)
  rw [hv,one_mul,←mul_smul,←realBCHLine_add,sub_add_cancel] at h
  exact h

def frozenEval (a j : ℕ) := T.observable ((A.frozen a) •
  (QuotientGroup.mk (Chowla.Freeze.valAt D (a + A.period*j) (A.middle (A.residue a))) : D.Space))

theorem near_frozen {a n N : ℕ} (hp : 1 ≤ p) (hH : 0 < H)
    (hT : T.ComplexityLE p) (hN : (N:ℝ) ≤ exp p*H)
    (ha : a + A.period*(n-1) < N)
    (hn : (A.period:ℝ)*n ≤ exp (-(osc s+4)*p)*H)
    (j : ℕ) (hj : j < n) :
    ‖T.eval (fun _ => ((a + A.period*j:ℕ):ℤ)) - A.frozenEval a j‖ ≤ exp (-(3*p)) := by
  let i := a + A.period*j
  have hi : i < N := lt_of_le_of_lt (Nat.add_le_add_left
    (Nat.mul_le_mul_left A.period (by omega : j ≤ n-1)) _) ha
  have hle : a ≤ i := Nat.le_add_right ..
  have hi' := (Nat.cast_le.mpr hi.le).trans hN
  have ha' := (Nat.cast_le.mpr hle).trans hi'
  have hd : |(i:ℝ)/H - a/H| ≤ exp (-(osc s+4)*p) := by
    rw [← sub_div,abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle)) hH.le),
      div_le_iff₀ hH]
    apply le_trans _ hn
    unfold i
    rw [Nat.cast_add,Nat.cast_mul,add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj.le) (Nat.cast_nonneg _)
  have hl : (T.lipBound:ℝ) ≤ exp p := by
    linarith [T.normBound.coe_nonneg,Niltest.observable_budget hT]
  change ‖T.observable (QuotientGroup.mk (evalAt T.orbit ((a + A.period*j:ℕ):ℤ))) -
    A.frozenEval a j‖ ≤ _
  rw [A.eval_split,frozenEval,frozen]
  refine (translate_diff T A.dir A.dir_length _ _ _).trans ?_
  have h₁ := value_diff s hp hH (A.initial_cost hT.1 hp (A.residue_bound a)) hi' ha'
  apply le_trans (mul_le_mul hl (h₁.trans (mul_le_mul_of_nonneg_right hd (exp_pos _).le))
    (abs_nonneg _) (exp_pos _).le)
  rw [←exp_add,←exp_add,exp_le_exp]
  linarith

theorem frozen_mean {N : ℕ} (hp : 1 ≤ p) (hT : T.ComplexityLE p)
    (hH : exp (selectCost s*p) ≤ H) (hN : exp (-p)*H ≤ N) (hN' : (N:ℝ) ≤ exp p*H)
    (hb : Bias D T 0 1 N p) :
    ∃ a n : ℕ, (a:ℝ) ≤ exp p*H ∧ exp (-(selectCost s*p))*H ≤ n ∧
      (n:ℝ) ≤ exp p * H ∧ exp (-(2*p)) ≤ ‖𝔼 j ∈ range n, A.frozenEval a j‖ := by
  have hH' := (exp_pos _).trans_le hH
  have hf : exp (-p) ≤ ‖𝔼 j ∈ range N, T.eval (fun _ => (j:ℤ))‖ := by
    simpa only [Bias,Nat.cast_one,one_mul,zero_add] using hb
  obtain ⟨a,n,hn,ha,hv,hf⟩ := select_progression hp hH hN A.period_pos
    (A.period_bound hT.1) hf
  have hn' : 0 < n := Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) hn)
  have hle := Nat.le_mul_of_pos_left (n-1) A.period_pos
  refine ⟨a,n,(Nat.cast_le.mpr (by omega : a ≤ N)).trans hN',hn,
    (Nat.cast_le.mpr (by omega : n ≤ N)).trans hN',?_⟩
  exact (ret_bound hp).trans (Chowla.Freeze.retain hn' hf (A.near_frozen hp hH' hT hN' ha hv))

end Axis
end Slicing

end
end AffineElliott
end
