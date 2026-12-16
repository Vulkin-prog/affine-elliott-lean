module

public import AffineElliott.CircleCost

/-! # A fixed-dimensional central decomposition shared by all tests -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla
open Chowla.Terminal
open Chowla.Direct (Geometry)
open Chowla.MarkedGraph (Supported UnitTest)
open Chowla.Levels (Word)
open Chowla.Vertical
open OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
open OAI.Erdos3
open scoped TensorProduct
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff
variable {s d m r : ℕ} {G : Geometry s d} {D : Scene} {p q : ℝ}

theorem uniform_modes (hd : d ≤ m) (hr : r ≤ d) (hp : 4 ≤ exp p)
    (hG : G.model.GeometryComplexityLE p)
    (v : Fin r → G.L) (hz : ∀ i (w : G.L), ⁅v i,w⁆ = 0)
    (hv : ∀ i a, rationalLogHeight (G.model.basis.repr (v i) a) ≤ p) :
    ∃ (J : Type) (inst : Fintype J), letI := inst
      ∃ k : J → Fin r → ℤ, (Fintype.card J:ℝ) ≤ exp p ^ modeDegree m ∧
        (∀ j i, |(k j i:ℝ)| ≤ exp p ^ capDegree m) ∧
        ∀ t : Nil G, t.ComplexityLE p → t.normBound ≤ 1 →
          ∃ U : J → Nil G, (∀ j, (U j).ComplexityLE (p+1) ∧
            (U j).normBound ≤ 1 ∧ Mode G v (k j) (U j)) ∧
          ∀ x, ‖(∑ j, (U j).eval x) - t.eval x‖ ≤ 1/(2*exp p^3)/2 := by
  let := G.model.metricSpace
  let A i := Central.action G.model (v i) (hz i)
  let L : ℝ≥0 := ⟨exp p,exp_nonneg _⟩
  let B : ℝ≥0 := ⟨exp (((m:ℝ)+3)*p),exp_nonneg _⟩
  have hB (i) (t : Vertical.Angle) (x : G.model.Space) :
      dist ((A i).act t x) x ≤ (B:ℝ) * ‖t‖ :=
    central_bound G.model (v i) (hz i) hd hG (hv i) t x
  have hO : (L:ℝ)*B ≤ exp p ^ (m+4) := by
    change exp p * exp (((m:ℝ)+3)*p) ≤ _
    rw [← exp_add,← exp_natCast_mul]
    exact le_of_eq (congrArg exp (by push_cast;ring))
  have hr' : (Fintype.card (Fin r):ℝ)+1 ≤ exp p := by
    rw [Fintype.card_fin]
    exact (add_le_add_left ((Nat.cast_le.mpr hr).trans hG.1) 1).trans (add_one_le_exp _)
  have hm' : Fintype.card (Fin r) ≤ m := by simpa using hr.trans hd
  obtain ⟨J,inst,k,V,hcard,hk,hV⟩ := torus A
    (fun i j => Central.commutes G.model (v i) (hz i) (v j) (hz j)) hB L
    (by positivity : 0 < 1/(2*exp p^3)/2)
  refine ⟨J,inst,k,hcard.trans (card_mode_bound hp hm' hr' (by positivity) hO),
    fun j i => (hk j i).trans (height_power_bound hp hm' hr' (by positivity) hO),?_⟩
  intro t ht ht₁
  have hlip : t.lipBound ≤ L := by
    apply NNReal.coe_le_coe.mp
    exact (le_add_of_nonneg_left (by positivity)).trans
      (RationalFilteredNilmanifold.Niltest.observable_budget ht)
  obtain ⟨hU,hchar,_,herr⟩ := hV t.observable (t.lipschitz.weaken hlip)
    (fun y => (t.norm_le y).trans (by exact_mod_cast ht₁))
  let U (j : J) : Nil G := {t with
    observable := V j t.observable
    lipBound := L
    normBound := 1
    lipschitz := (hU j).1
    norm_le := by simpa using (hU j).2}
  refine ⟨U,fun j => ⟨?_,le_rfl,?_⟩,fun x => herr (QuotientGroup.mk
    (G.model.filtration.realification.polynomialOrbitEval _ x t.orbit))⟩
  · refine ⟨RationalFilteredNilmanifold.GeometryComplexityLE.mono _ hG (by linarith),?_⟩
    change log (2+((1:ℝ≥0):ℝ)+exp p) ≤ p+1
    rw [NNReal.coe_one,log_le_iff_le_exp (by positivity),exp_add]
    nlinarith [add_one_le_exp 1]
  · intro i a y
    have h₁ := hchar j i (a : Vertical.Angle) y
    unfold A at h₁
    rw [Central.action_coe] at h₁
    exact h₁

end LastBlock

end
end AffineElliott
end
