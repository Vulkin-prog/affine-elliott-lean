module

public import AffineElliott.MalcevQuotient
public import AffineElliott.MetricHeights
public import AffineElliott.FrameMetric
public import PaperLib.Dynamics.NilfactorGowers.MalcevBounds

/-! # Quantitative comparison of the two right-invariant metrics -/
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

theorem small_expansion (d : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (c : Fin d → Fin d → Fin d → ℝ),
      (∀ i j r : Fin d, r ≤ max i j → c i j r = 0) →
      ∀ p δ : ℝ, 1 ≤ p → (∀ i j r, |c i j r| ≤ exp (2*p)) → 0 ≤ δ → δ ≤ 1 →
      ∀ x : Fin d → ℝ, (∀ i, |x i| ≤ δ) →
        ∑ i, |expToMalcev c x i| ≤ exp (A*p)*δ := by
  obtain ⟨C,hC,E,he⟩ := exists_expToMalcev_lip d
  refine ⟨(d:ℝ)+C+2*E,by linarith [Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) E],?_⟩
  intro c ht p δ hp hc hδ hδ' x hx
  have hb := he c (exp (2*p)) 1 δ x 0 (one_le_exp_iff.mpr (by linarith)) le_rfl hδ hc
    (fun i => (hx i).trans hδ') (by simp) (by simpa using hx)
  rw [expToMalcev_zero ht] at hb
  simp only [Pi.zero_apply,sub_zero,mul_one] at hb
  refine (sum_le_sum (fun i _ => hb i)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hδ
  have hd : (d:ℝ) ≤ exp (d*p) := by simpa [Height] using (Height.bound hp (le_refl d))
  have hC' : C ≤ exp (C*p) := by
    have : 0 ≤ C := by linarith
    exact (le_mul_of_one_le_right this hp).trans (by linarith [Real.add_one_le_exp (C*p)])
  calc
    _ ≤ exp (d*p) * (exp (C*p) * exp (2*p)^E) := by gcongr
    _ = _ := by rw [←exp_natCast_mul,←exp_add,←exp_add]; congr 1;ring

open NilpotentLieBCHGroup
open scoped NNReal
variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

def logCost (k d : ℕ) : ℝ := metricDegree (step k d) d 2

theorem near_log (hc : RationalAt D.basis p) (hp : 1 ≤ p) (g : D.RealGroup) :
    letI := rightMetricSpace (hnil:=D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
    exp (logCost k d*p) * dist 1 g < 1 →
    ∀ i, |logarithm D g i| ≤ exp (logCost k d*p)*dist 1 g := by
  let e := D.basis.baseChange ℝ
  let := rightMetricSpace (hnil:=D.filtration.realification.lowerCentralSeries_eq_bot) e
  let C := bchLogMetricConstant (step k d) (Fintype.card (Fin d)) ⌈exp p⌉₊ 1
  have hb : (C:ℝ) ≤ exp (logCost k d*p) := by
    unfold C
    rw [Fintype.card_fin]
    exact (Height.ceil hp).logMetric hp (le_refl d) _
  have hst (i j r : Fin d) :
      algebraMap ℚ ℝ (lieStructureConstants D.basis i j r) = e.repr ⁅e i,e j⁆ r := by
    change coeff D.basis i j r = constants (D.basis.baseChange ℝ) i j r
    rw [base_constants]
  intro hn i
  have hl := mul_le_mul_of_nonneg_right hb (dist_nonneg (x:=(1:D.RealGroup)) (y:=g))
  have hg := norm_coordinates_le_of_near_one e (lieStructureConstants D.basis) hst
    (fun i j r => rationalHeightLE_ceil_exp (hc i j r)) 1 le_rfl g (hl.trans_lt hn)
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (logarithm D g) i).trans (hg.trans hl)

end Standard
end Malcev

end
end AffineElliott
end
