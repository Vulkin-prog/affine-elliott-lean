module

public import AffineElliott.AdaptedGrid

/-! # An adapted metric with a polynomial Lipschitz multiplier -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Adapted Chowla.Direct Chowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open scoped TensorProduct NNReal
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ} {p q : ℝ}
variable {D : RationalFilteredNilmanifold L s d}

variable {σ : Type*} [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

namespace BasisGrid

variable (B : BasisGrid D p) {w : σ → ℕ}

def factor (d : ℕ) (p : ℝ) : ℝ≥0 := ⟨exp ((adaptedDegree d:ℝ)*p), (exp_pos _).le⟩

theorem original_dist_le (x y : D.Space) :
    @dist D.Space D.metricSpace.toDist x y ≤
      exp ((adaptedDegree d:ℝ)*p) * @dist B.model.Space B.model.metricSpace.toDist x y := by
  let H := ⌈exp p⌉₊
  have hreal (j i) : |(D.basis.baseChange ℝ).repr ((B.A.basis.baseChange ℝ) i) j| ≤ (H:ℝ≥0) := by
    rw [Basis.baseChange_apply, Basis.baseChange_repr_tmul]
    simpa only [Rat.smul_def, mul_one, NNReal.coe_natCast] using (B.A.forward i j).abs_real_le
  have h := NilpotentLieBCHGroup.basisQuotientDist_change_le
    (B.A.basis.baseChange ℝ) (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 H hreal x y
  simp only [Fintype.card_fin] at h
  have hp := B.one
  have hm := (Height.bound hp (le_refl (d+d+1))).mul
    ((Height.ceil hp).add (Height.bound hp (le_refl 1)) hp)
  have ht : (coordinateLipschitzBound d d H : ℝ) ≤ exp ((adaptedDegree d:ℝ)*p) := by
    have h' := hm.mono (zero_le_one.trans hp)
      (show _ ≤ adaptedDegree d by unfold adaptedDegree;omega)
    simpa [coordinateLipschitzBound,Height,H] using h'
  let := B.model.metricSpace
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (@dist_nonneg B.model.Space B.model.metricSpace.toPseudoMetricSpace x y))
  convert h using 1 <;> rfl

/-- The orbit and the function on cosets are definitionally identical.
Only the metric changes. -/
def rebase (T : D.Niltest w) : B.model.Niltest w where
  orbit := T.orbit
  observable := T.observable
  normBound := T.normBound
  lipBound := T.lipBound * factor d p
  norm_le := T.norm_le
  lipschitz := by
    let := B.model.metricSpace
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have ht : dist (T.observable x) (T.observable y) ≤
        (T.lipBound:ℝ) * @dist D.Space D.metricSpace.toDist x y := by
      let := D.metricSpace
      exact T.lipschitz.dist_le_mul x y
    rw [NNReal.coe_mul, mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left (B.original_dist_le x y) T.lipBound.coe_nonneg)

theorem rebase_eval (T : D.Niltest w) (z : σ → ℤ) :
    (B.rebase T).eval z = T.eval z := rfl

theorem rebase_norm (T : D.Niltest w) :
    (B.rebase T).normBound = T.normBound := rfl

theorem rebase_complexity {T : D.Niltest w} (h : T.ComplexityLE p) :
    (B.rebase T).ComplexityLE ((1+(adaptedDegree d:ℝ))*p) := by
  have hp := zero_le_one.trans B.one
  have he : p+(adaptedDegree d:ℝ)*p ≤ (1+(adaptedDegree d:ℝ))*p := by linarith
  have hh : 1 ≤ exp ((adaptedDegree d:ℝ)*p) := Real.one_le_exp (by positivity)
  refine ⟨B.geometry.mono _ ((le_add_of_nonneg_left hp).trans he), ?_⟩
  change Real.log (2+(T.normBound:ℝ)+(T.lipBound:ℝ)*exp ((adaptedDegree d:ℝ)*p)) ≤ _
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  calc
    _ ≤ (2+(T.normBound:ℝ)+(T.lipBound:ℝ)) * exp ((adaptedDegree d:ℝ)*p) := by
      rw [add_mul]
      exact add_le_add_left (le_mul_of_one_le_right (by positivity) hh) _
    _ ≤ exp p * exp ((adaptedDegree d:ℝ)*p) :=
      mul_le_mul_of_nonneg_right (RationalFilteredNilmanifold.Niltest.observable_budget h)
        (exp_pos _).le
    _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr he

end BasisGrid
end LastBlock

end
end AffineElliott
end
