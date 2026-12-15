module

public import AffineElliott.RationalSamples

/-! # The rational supremum on Haar residues -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k d M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {z : ℝ}
    {s : Fin k → GeneralSite} {c : Fin k → Candidate} {w : ℕ → ℂ}

/-- Haar integral of the arithmetic amplitude against a single
rational polynomial, defined by the finite-quotient limit. -/
def RationalTest.haar (R : RationalTest d) (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (z : ℝ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) :=
  limUnder atTop fun J => R.avg (capModulus M ⌊z⌋₊ J) (capRow a b M ⌊z⌋₊ J s c w)

/-- The supremum is taken after the limit for each test. -/
def haarMax (d : ℕ) (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (z : ℝ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) :=
  ⨆ R : RationalTest d, ‖R.haar a b M z s c w‖

theorem rational_limits (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hq : ∀ j, ((c j).q:ℝ) ≤ z) (s : Fin k → GeneralSite) (d : ℕ) :
    (∀ R : RationalTest d,
      Tendsto (fun J => R.avg (capModulus M ⌊z⌋₊ J) (capRow a b M ⌊z⌋₊ J s c w))
        atTop (𝓝 (R.haar a b M z s c w)) ∧
      Tendsto (sampleAvg (R.row (arithmeticRow a b z s c w))) atTop (𝓝 (R.haar a b M z s c w))) ∧
    Tendsto (fun J => residueMax d (capModulus M ⌊z⌋₊ J) (capRow a b M ⌊z⌋₊ J s c w))
      atTop (𝓝 (haarMax d a b M z s c w)) := by
  have hz := (Nat.cast_nonneg _).trans (hq ⟨0,ha.1⟩)
  have hq' (j) := Nat.le_floor (hq j)
  rw [arithmetic_floor hz]
  let U := fun J => capRow a b M ⌊z⌋₊ J s c w
  apply uniform_sample_sup (A:=fun J (R : RationalTest d) => R.avg (capModulus M ⌊z⌋₊ J) (U J))
    (P:=fun J n R => sampleAvg (R.row (U J)) n)
    (V:=fun n R => sampleAvg (R.row (arithmeticRow a b ⌊z⌋₊ s c w)) n)
  · exact fun J R => average_norm_le (capModulus_pos hM _ J) (capRow_weight a b J hw hq') R
  · intro J R
    exact sampleAvg_periodic (Nat.mul_pos (capModulus_pos hM _ J) R.pos)
      (R.weight (capRow_weight a b J hw hq'))
  intro J N hJ hN R
  exact (samples_close (u:=fun i => U (J i)) (v:=fun _ => arithmeticRow a b ⌊z⌋₊ s c w) hN
    (sample_cap ha hM (fun _ => hw) hN hJ (Eventually.of_forall fun _ => hq') (fun _ => s) d) R).1

theorem haarMax_sample (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hq : ∀ j, ((c j).q:ℝ) ≤ z) (s : Fin k → GeneralSite) (d : ℕ) :
    Tendsto (sampleMax d (arithmeticRow a b z s c w)) atTop (𝓝 (haarMax d a b M z s c w)) := by
  have hz := (Nat.cast_nonneg _).trans (hq ⟨0,ha.1⟩)
  have hq' (j) := Nat.le_floor (hq j)
  let U := fun J => capRow a b M ⌊z⌋₊ J s c w
  let u := fun J => residueMax d (capModulus M ⌊z⌋₊ J) (U J)
  have h := (rational_limits ha hM hw hq s d).2
  rw [arithmetic_floor hz,← h.limUnder_eq]
  apply (sample_limits (u:=u) (p:=fun J => sampleMax d (U J)) (v:=sampleMax d
    (arithmeticRow a b ⌊z⌋₊ s c w)) (fun J => sampleMax_periodic (capModulus_pos hM _ J)
      (capRow_weight a b J hw hq') d) ?_).2
  intro J N hJ hN
  simp only [dist_eq_norm]
  exact tendsto_zero_iff_norm_tendsto_zero.mp
    (sampleMax_close (u:=fun i => U (J i)) (v:=fun _ => arithmeticRow a b ⌊z⌋₊ s c w) hN
      (sample_cap ha hM (fun _ => hw) hN hJ (Eventually.of_forall fun _ => hq') (fun _ => s) d))

theorem polynomial_hasHaar (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (d : ℕ) :
    (polynomialTest a b d).HasHaar M (haarMax d a b M) := by
  intro w s c z hw
  let f := fun i => arithmeticRow a b (z i) (s i) (c i) (w i)
  constructor
  · intro hq he
    exact arithmetic_escape hGRH ha hM hw hq he s (d:=d) (S:=fun i => sampleMax d (f i))
      (hq.mono fun i hi => haarMax_sample ha hM (hw i) hi (s i) d) (fun _ => sampleMax_small)
  intro W hW hz
  let U := fun i => capRow a b M (W i) (W i) (s i) (c i) (w i)
  let B := fun i => bandProduct (s i) (c i) (W i) (z i)
  let g := fun i n => B i * U i n
  apply arithmetic_tail ha hM hw hW hW hz s (d:=d) (S:=fun i => sampleMax d (f i))
    (T:=fun i => sampleMax d (g i))
  · exact hz.mono fun i hi => haarMax_sample ha hM (hw i)
      (fun j => (Nat.cast_le.mpr (hi.2 j)).trans hi.1) (s i) d
  · filter_upwards [hz] with i hi
    have hU : Weight (capModulus M (W i) (W i)) (U i) :=
      capRow_weight a b (W i) (hw i) hi.2
    have hg : Weight (capModulus M (W i) (W i)) (g i) := by
      refine ⟨fun n => by unfold g; rw [hU.1 _],fun n => ?_⟩
      rw [show g i n = B i * U i n from rfl,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (bandProduct_bound _ _ _ _)).trans (hU.2 n)
    have hp := sampleMax_periodic (capModulus_pos hM _ _) hg d
    rw [show g i = (fun n => B i * U i n) from rfl,residueMax_scale] at hp
    simpa only [polynomialTest,pow_one] using hp
  exact fun _ hn h => sampleMax_close (u:=f) (v:=g) hn h

end
end AffineElliott
end
