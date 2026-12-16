module

public import AffineElliott.FixedReconstruction

/-! # Descending invariant nilsequences with the same orbit values -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Module OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open scoped TensorProduct NNReal

def descentLoss (s d : ℕ) : ℝ := 5*(reconDegree s d 2:ℝ)+5

theorem descentLoss_one (s d : ℕ) : 1 ≤ descentLoss s d := by
  unfold descentLoss
  linarith [Nat.cast_nonneg (α:=ℝ) (reconDegree s d 2)]

/- From the ideal-invariant quotient construction of the OpenAI library.
The analytic cost here uses fixed ambient dimension d and quotient rank ≤ d. -/
theorem descend_invariant (t : ℕ) {L σ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d n : ℕ} (D : RationalFilteredNilmanifold L s d) (I : LieIdeal ℚ L)
    [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ I))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ I))] [T2Space (ℝ ⊗[ℚ] (L ⧸ I))]
    (hI : D.filtration.layer (t + 1) ≤ I.toSubmodule)
    (Q : RationalFilteredNilmanifold (L ⧸ I) t n)
    (hQF : Q.filtration = D.filtration.quotientLie I hI)
    (hQL : Q.lattice = D.lattice.map (D.filtration.quotientStepHom I hI))
    {w : σ → ℕ} (T : D.Niltest w) (p : ℝ) :
    n ≤ d → 1 ≤ p → T.ComplexityLE p → Q.GeometryComplexityLE p →
    (∀ i j, rationalLogHeight (Q.basis.repr (lieQuotientMap I (D.basis j)) i) ≤ p) →
    (∀ z : D.RealGroup, z.coord ∈ I.toSubmodule.baseChange ℝ → ∀ x,
      T.observable (z • x) = T.observable x) →
    ∃ S : Q.Niltest w, S.orbit = D.idealQuotientOrbit I hI Q hQF T.orbit ∧
      S.normBound = T.normBound ∧ S.ComplexityLE (descentLoss t d * p) ∧
      (∀ x : D.RealGroup, S.observable (QuotientGroup.mk
        (NilpotentLieBCHGroup.realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I) x)) =
        T.observable (QuotientGroup.mk x)) ∧
      (∀ x, S.eval x = T.eval x) ∧ (T.UnitIntervalValued → S.UnitIntervalValued) := by
  intro hn hp hT hQ he hinv
  let H := ⌈Real.exp p⌉₊
  obtain ⟨S, hSo, hSn, hSl, hObs, hSe, hPos⟩ := D.exists_idealInvariant_niltest I hI Q hQF hQL T hinv H
    (one_le_ceil_exp p) (fun i j => rationalHeightLE_ceil_exp (he i j))
    (fun i j k => rationalHeightLE_ceil_exp (hQ.2.2.1 i j k))
  have hB : (T.normBound : ℝ) ≤ Real.exp p := by
    linarith [T.observable_budget hT, T.lipBound.coe_nonneg]
  have hL : (T.lipBound : ℝ) ≤ Real.exp p := by
    linarith [T.observable_budget hT, T.normBound.coe_nonneg]
  let r := 5*((reconDegree t d 2:ℝ)*p)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hK : (S.lipBound : ℝ) ≤ exp r := by
    rw [hSl]
    exact recon_lip t d hp hn (Height.ceil hp) hL hB
  have hnum : 2 + (S.normBound : ℝ) + (S.lipBound : ℝ) ≤ Real.exp (r + p + 4) := by
    have hSn' : (S.normBound : ℝ) ≤ Real.exp (r + p) := by
      rw [hSn]
      exact hB.trans (Real.exp_le_exp.mpr (by linarith))
    have hSl' : (S.lipBound : ℝ) ≤ Real.exp (r + p) :=
      hK.trans (Real.exp_le_exp.mpr (by linarith))
    calc
      _ ≤ 4 * Real.exp (r + p) := by linarith [Real.one_le_exp (show 0 ≤ r + p by linarith)]
      _ ≤ Real.exp 4 * Real.exp (r + p) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (4 : ℝ)]) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hbound : r + p + 4 ≤ descentLoss t d * p := by
    unfold r descentLoss
    linarith
  refine ⟨S, hSo, hSn, ⟨hQ.mono Q ((by linarith : p ≤ r + p + 4).trans hbound), ?_⟩,
    hObs, hSe, hPos⟩
  exact ((Real.log_le_iff_le_exp (by positivity)).mpr hnum).trans hbound


end LastBlock

end
end AffineElliott
end
