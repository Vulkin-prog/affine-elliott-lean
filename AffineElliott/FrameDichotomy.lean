module

public import AffineElliott.FramePhase
public import PaperLib.Dynamics.NilfactorGowers.MalcevInduction

/-! # A horizontal obstruction at a polynomial cost in fixed dimension -/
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
open Chowla.Subdirect PowerPhase

def rate (s d C : ℕ) : ℕ := (2 * frameCost s d + 3)*C

theorem ratio (s d C : ℕ) (p : ℝ) :
    (cost s d p / delta s d p)^C = exp ((rate s d C:ℝ)*p) := by
  unfold rate cost delta
  rw [←exp_sub,←exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem character (hs : 2 ≤ s) (hd : 1 ≤ d) {C : ℕ}
    (ht : CoordDichotomyForDeg s d A.deg C)
    (T : D.Niltest wt) (hp : 1 ≤ p) (hT : T.ComplexityLE p)
    (hA : Height p (gridCost s d) A.B) (hn : 1 ≤ N)
    (hb : Bias D T 0 q N p) (ha : ¬ Avoids D T ⊤) :
    ∃ k : Fin d → ℤ, k ≠ 0 ∧ IsCoordHorizChar A.c k ∧
      (∀ i, |(k i:ℝ)| ≤ exp ((rate s d C:ℝ)*p)) ∧
      smoothnessNorm s N (A.tracePhase T q k) ≤ exp ((rate s d C:ℝ)*p) := by
  have h := ht.2 (cost s d p) (delta s d p) T.normBound (T.lipBound * (A.B:ℝ)) N
    A.c (A.path T q) (A.obs T) (A.malcev hp hT.1 hA hs hd)
    (A.lattice hs) (A.path_poly T q) (exp_pos _) (delta_le _ _ hp) hn
    T.normBound.coe_nonneg (by positivity) (A.continuous_obs T) (A.periodic hs T)
    (fun _ => T.norm_le _) (A.lip hs T) (A.discrepancy hs T hp hT hA hb ha)
  rw [ratio] at h
  exact h

def found (T : D.Niltest wt) (q N : ℕ) (P : ℝ) : Prop :=
  ∃ χ : L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ Horizontal χ ∧
    (∀ i, ∃ k : ℤ, χ (D.basis i) = k ∧ |(k:ℝ)| ≤ exp P) ∧
    smoothnessNorm s N (phase (powerRow T χ q)) ≤ exp P

theorem obstruction (hs : 2 ≤ s) (hd : 1 ≤ d) {C : ℕ}
    (ht : ∀ deg : Fin d → ℕ, (∀ r, 1 ≤ deg r ∧ deg r ≤ s) → Monotone deg →
      CoordDichotomyForDeg s d deg C)
    (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    (T : D.Niltest wt) (hp : 1 ≤ p) (hT : T.ComplexityLE p) (hn : 1 ≤ N)
    (hb : Bias D T 0 q N p) (ha : ¬ Avoids D T ⊤) :
    found T q N (((gridCost s d + rate s d C:ℕ):ℝ)*p) := by
  obtain ⟨A,hA⟩ := get_frame hp hT.1 hw
  obtain ⟨k,hk,hc,hk',hsm⟩ := A.character hs hd (ht _ A.deg_bounds A.mono) T hp hT hA hn hb ha
  refine ⟨A.form k,A.form_ne hk,A.form_horizontal hc,?_,?_⟩
  · intro i
    refine ⟨k (A.perm i),A.form_basis k i,(hk' _).trans (exp_le_exp.mpr ?_)⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left _ _) (zero_le_one.trans hp)
  · rw [A.phase_eq T q hc,Nat.cast_add,add_mul,exp_add]
    exact (smoothnessNorm_nsmul_le _ _ _ _).trans
      (mul_le_mul hA hsm (smoothnessNorm_nonneg _ _ _) (exp_pos _).le)

end Frame
end BCHCoordinates

end
end AffineElliott
end
