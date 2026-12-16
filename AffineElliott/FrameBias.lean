module

public import AffineElliott.FrameMetric
public import AffineElliott.FrameMean
public import AffineElliott.FrameCharacter
public import Chowla.StepDrop.Statement

/-! # Discrepancy on the correctly indexed progression -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace BCHCoordinates
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module QuotientGroup
open scoped TensorProduct
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d} {w : Fin d → ℕ}

namespace Frame
variable (A : Frame D w)
open NilpotentLieBCHGroup
variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {σ : Type*} {v : σ → ℕ}

open Chowla.StepDrop LastBlock AddCircle MeasureTheory
open scoped BigOperators
variable {p : ℝ} {q N : ℕ}

def path (T : D.Niltest wt) (q : ℕ) (n : ℤ) :=
  A.coords (evalAt T.orbit ((q:ℤ) * (n-1)))

theorem path_poly (T : D.Niltest wt) (q : ℕ) :
    IsCoordPolySeq A.deg A.c (A.path T q) := by
  unfold path
  simpa only [sub_eq_add_neg,mul_add,mul_neg,mul_one] using
    (A.polySeq T.orbit).comp_affine q (-q)

theorem average (T : D.Niltest wt) (q N : ℕ) :
    (N : ℂ)⁻¹ * ∑ n ∈ Icc 1 N, A.obs T (A.path T q (n:ℤ)) =
      𝔼 i ∈ Finset.range N, T.eval (fun _ => 0 + (q:ℤ) * i) := by
  rw [expect_eq_sum_div_card,card_range,div_eq_inv_mul]
  congr 1
  refine sum_bij' (fun n _ => n-1) (fun i _ => i+1) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    have := mem_Icc.mp hn
    rw [mem_range]
    omega
  · intro i hi
    have := mem_range.mp hi
    rw [mem_Icc]
    omega
  · intro n hn
    have := mem_Icc.mp hn
    omega
  · intro i hi; omega
  intro n hn
  rw [obs,path,A.point_coords,Nat.cast_sub (mem_Icc.mp hn).1,Nat.cast_one,zero_add]
  rfl

def delta (s d : ℕ) (p : ℝ) := exp (-((frameCost s d:ℝ)+3)*p)

theorem delta_le (s d : ℕ) (hp : 1 ≤ p) : delta s d p ≤ 1 := by
  rw [delta,exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (zero_le_one.trans hp)

theorem budget (T : D.Niltest wt) (hp : 1 ≤ p) (hT : T.ComplexityLE p)
    (hA : Height p (gridCost s d) A.B) :
    delta s d p * ((T.normBound:ℝ) + (T.lipBound:ℝ)*A.B) < exp (-p) := by
  have hp' := zero_le_one.trans hp
  have hb : (1:ℝ) ≤ A.B := by exact_mod_cast A.pos
  have hU : (T.normBound:ℝ) + (T.lipBound:ℝ) ≤ exp p := by
    linarith [Niltest.observable_budget hT]
  have hle : (T.normBound:ℝ) + (T.lipBound:ℝ)*A.B ≤ exp p * exp ((frameCost s d:ℝ)*p) := by
    apply le_trans _ (mul_le_mul hU
      (hA.mono hp' (by unfold frameCost;omega : gridCost s d ≤ frameCost s d))
      (Nat.cast_nonneg _) (exp_pos _).le)
    rw [add_mul]
    exact add_le_add_left (le_mul_of_one_le_right (T.normBound.coe_nonneg) hb) _
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (exp_pos _).le)
  rw [←exp_add,←exp_add,exp_lt_exp]
  linarith

theorem discrepancy (hs : 2 ≤ s) (T : D.Niltest wt) (hp : 1 ≤ p)
    (hT : T.ComplexityLE p) (hA : Height p (gridCost s d) A.B)
    (hb : Bias D T 0 q N p) (ha : ¬ Avoids D T ⊤) :
    delta s d p * ((T.normBound:ℝ) + (T.lipBound:ℝ)*A.B) <
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Icc 1 N, A.obs T (A.path T q (n:ℤ)) -
        ∫ t, A.obs T t ∂unitCubeMeasure d‖ := by
  unfold Avoids at ha
  push Not at ha
  obtain ⟨z,_,_,u,hz,hu⟩ := ha
  rw [A.zero_mean hs T hu hz,sub_zero,A.average]
  exact (A.budget T hp hT hA).trans_le hb

end Frame
end BCHCoordinates

end
end AffineElliott
end
