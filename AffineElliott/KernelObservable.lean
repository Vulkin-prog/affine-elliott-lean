module

public import AffineElliott.TranslationLip
public import Chowla.Horizontal.Pull

/-! # Transport of observables to a fixed horizontal kernel -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open OAI.Erdos3.RationalFilteredNilmanifold Module
open scoped TensorProduct NNReal
open Chowla Chowla.Horizontal

def kernelLoss (d : ℕ) : ℝ := 8 * subDegree d

def observableLoss (s d : ℕ) : ℝ :=
  (1 + (leftDegree s d 12:ℝ) + linearDegree d 10) + kernelLoss d

theorem observable_pos (s d : ℕ) : 0 < observableLoss s d := by
  unfold observableLoss kernelLoss
  positivity

variable {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
  [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s t d e a : ℕ} {p : ℝ}
  {D : RationalFilteredNilmanifold L s d} {E : RationalFilteredNilmanifold K t e}

theorem fixed_observable {x y A B : ℝ} (hp : 1 ≤ p) (hy : 0 ≤ y)
    (hb : 0 ≤ B) (hx : 2+x+y ≤ exp p)
    (hx' : 0 ≤ 2+x) (hA : A ≤ exp (((leftDegree s d 12:ℝ)*p)))
    (hB : B ≤ exp (((linearDegree d 10:ℝ)*p))) :
    2+x+y*(A*B) ≤ exp (observableLoss s d*p) := by
  let q := ((leftDegree s d 12:ℝ)*p)
  let r := ((linearDegree d 10:ℝ)*p)
  have hq : 1 ≤ exp q := Real.one_le_exp (by unfold q; positivity)
  have hr : 1 ≤ exp r := Real.one_le_exp (by unfold r; positivity)
  calc
    _ ≤ (2+x)*(exp q*exp r)+y*(exp q*exp r) := by
      apply add_le_add (le_mul_of_one_le_right hx' (one_le_mul_of_one_le_of_one_le hq hr))
      exact mul_le_mul_of_nonneg_left (mul_le_mul hA hB hb (exp_pos _).le) hy
    _ = (2+x+y)*(exp q*exp r) := by ring
    _ ≤ exp p * (exp q*exp r) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ ≤ _ := by
      rw [← exp_add,← exp_add,exp_le_exp]
      have ht : 0 ≤ kernelLoss d*p := by unfold kernelLoss; positivity
      unfold observableLoss q r
      linarith

theorem fixed_pull_observable (ι : K →ₗ⁅ℚ⁆ L) (hp : 1 ≤ p)
    (hφ : E.lattice ≤ D.lattice.comap (mapOfSteps ι))
    (hE : E.GeometryComplexityLE (kernelLoss d*p)) (he : e ≤ d)
    (hb : ∀ i j, rationalLogHeight (D.basis.repr (ι (E.basis i)) j) ≤ 4*(p+1)+1)
    (T : D.Niltest wt) (hT : T.ComplexityLE p)
    (g : D.RealGroup)
    (hg : ∀ i, |(D.basis.baseChange ℝ).repr g.coord i| ≤ exp (6*(p+1)))
    (v : E.filtration.realification.PolynomialOrbit wt) :
    ∃ S : E.Niltest wt, S.ComplexityLE (observableLoss s d*p) ∧ S.normBound = T.normBound ∧
      S.orbit = v ∧ ∀ x : E.RealGroup, S.observable (QuotientGroup.mk x) =
        T.observable (QuotientGroup.mk (g * realificationMap
          (hnil := E.filtration.lowerCentralSeries_eq_bot)
          (hM := D.filtration.lowerCentralSeries_eq_bot) ι x)) := by
  let := E.metricSpace
  let := D.metricSpace
  obtain ⟨A,hA,hleft⟩ := left_lip (a:=12) hp hT.1 g (fun i =>
    (hg i).trans (exp_le_exp.mpr (by push_cast;linarith)))
  let H := ⌈exp (4*(p+1)+1)⌉₊
  have hH : (H:ℝ) ≤ exp (((10:ℕ):ℝ)*p) :=
    (ceil_exp_le_exp_add_one (by positivity)).trans (exp_le_exp.mpr (by push_cast;linarith))
  let B := coordinateLipschitzBound (Fintype.card (Fin d)) (Fintype.card (Fin e)) H
  have hB : (B:ℝ) ≤ exp ((linearDegree d 10:ℝ)*p) := by
    simpa only [Fintype.card_fin,B] using coordinate_lip (B:=H) hp he (by simpa using hH)
  have hmap := lipschitz_realificationMap_quotient
    E.basis D.basis ι E.lattice D.lattice hφ E.grid D.grid E.grid_pos D.grid_pos
    E.outer_grid D.outer_grid H (fun k i => rationalHeightLE_ceil_exp (hb i k))
  let φ := realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot) ι
  let f := cosetMap E.realLattice D.realLattice φ
    (realificationMap_subgroup ι E.lattice D.lattice hφ)
  let S : E.Niltest wt := {
    orbit := v
    observable := fun x => T.observable (g • f x)
    normBound := T.normBound
    lipBound := T.lipBound * (A*B)
    norm_le := fun _ => T.norm_le _
    lipschitz := T.lipschitz.comp (hleft.comp hmap) }
  refine ⟨S,⟨hE.mono E ?_,?_⟩,rfl,rfl,fun _ => rfl⟩
  · unfold observableLoss
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (zero_le_one.trans hp)
  · apply (Real.log_le_iff_le_exp (by positivity)).mpr
    change 2 + (T.normBound : ℝ) + ((T.lipBound*(A*B):ℝ≥0):ℝ) ≤ _
    rw [NNReal.coe_mul,NNReal.coe_mul]
    exact fixed_observable hp T.lipBound.coe_nonneg B.coe_nonneg
      (Niltest.observable_budget hT) (by positivity) hA hB

theorem fixed_pull (ι : K →ₗ⁅ℚ⁆ L) (hp : 1 ≤ p)
    (hφ : E.lattice ≤ D.lattice.comap (mapOfSteps ι))
    (hE : E.GeometryComplexityLE (kernelLoss d*p)) (he : e ≤ d)
    (hb : ∀ i j, rationalLogHeight (D.basis.repr (ι (E.basis i)) j) ≤ 4*(p+1)+1)
    (T : D.Niltest wt) (hT : T.ComplexityLE p)
    (g : D.RealGroup)
    (hg : ∀ i, |(D.basis.baseChange ℝ).repr g.coord i| ≤ exp (6*(p+1)))
    (v : E.filtration.realification.PolynomialOrbit wt) :
    ∃ S : E.Niltest wt, S.ComplexityLE (observableLoss s d*p) ∧ S.normBound = T.normBound ∧
      ∀ n : ℕ, S.eval (fun _ => n) = T.observable
        (QuotientGroup.mk (g * realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
          (hM := D.filtration.lowerCentralSeries_eq_bot) ι (atN v n))) := by
  obtain ⟨S,hS,hs,hv,hf⟩ := fixed_pull_observable ι hp hφ hE he hb T hT g hg v
  refine ⟨S,hS,hs,fun n => ?_⟩
  rw [Niltest.eval,hv,hf]
  rfl

end LastBlock

end
end AffineElliott
end
