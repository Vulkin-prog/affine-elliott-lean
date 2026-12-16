module

public import AffineElliott.PairGeometry

/-! # Lipschitz cost of multiplying two bounded niltests -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Direct Chowla.Terminal Chowla.StepDrop Chowla.Pair
open Chowla.Levels Chowla.MarkedGraph
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open scoped TensorProduct NNReal BigOperators
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff
variable {s d : ℕ} {p r : ℝ} {G : Geometry s d}

theorem cross_lip {X : Type*} [PseudoMetricSpace X] {f g : X → ℂ} {a b : ℝ≥0}
    (hf : LipschitzWith a f) (hg : LipschitzWith b g)
    (ha : ∀ x, ‖f x‖ ≤ 1) (hb : ∀ x, ‖g x‖ ≤ 1) :
    LipschitzWith (a+b) (fun x => f x * star (g x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_add,add_mul,dist_eq_norm_sub]
  calc
    _ = ‖(f x - f y) * star (g x) + f y * star (g x - g y)‖ := by
      rw [star_sub]; congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (by
        rw [norm_mul,norm_star]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hb x)).trans
          (by simpa [dist_eq_norm_sub] using hf.dist_le_mul x y))
      (by
        rw [norm_mul,norm_star]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ha y)).trans
          (by simpa [dist_eq_norm_sub] using hg.dist_le_mul x y)))

theorem pair_observable {a b l : ℝ≥0}
    (hp : 2 ≤ p) (ha : (a:ℝ) ≤ exp p) (hb : (b:ℝ) ≤ exp p) (hl : (l:ℝ) ≤ exp (3*p)) :
    2+(1:ℝ) + ((a*l+b*l:ℝ≥0):ℝ) ≤ exp (6*p) := by
  rw [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_mul]
  have h (x : ℝ≥0) (hx : (x:ℝ) ≤ exp p) : (x:ℝ)*l ≤ exp (4*p) := by
    apply (mul_le_mul hx hl l.coe_nonneg (exp_pos _).le).trans
    rw [←exp_add,exp_le_exp]; linarith
  have he : 3 ≤ exp (4*p) := by linarith [add_one_le_exp (4*p)]
  have ht : 3 ≤ exp (2*p) := by linarith [add_one_le_exp (2*p)]
  rw [show 6*p = 2*p+4*p by ring,exp_add]
  linarith [h a ha,h b hb,mul_le_mul_of_nonneg_right ht (exp_pos (4*p)).le]

theorem shrink_product {A B : Nil G} (T : Nil (doubled G)) (hp : 2 ≤ p)
    (hA : A.ComplexityLE p) (hB : B.ComplexityLE p)
    (ha : A.normBound ≤ 1) (hb : B.normBound ≤ 1) (ht : T.normBound ≤ 1)
    (hobs : ∀ z, T.observable z =
      A.observable (Joint.view (fun _ : Bool => G) false z) *
        star (B.observable (Joint.view (fun _ : Bool => G) true z))) :
    ∃ S : Nil (doubled G), S.ComplexityLE (6*p) ∧ S.orbit = T.orbit ∧
      S.observable = T.observable ∧ (∀ x, S.eval x = T.eval x) := by
  let : TopologicalSpace (ℝ ⊗[ℚ] (Bool → G.L)) := (doubled G).topology
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Bool → G.L)) := (doubled G).topologicalAdd
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] (Bool → G.L)) := (doubled G).continuousSMul
  let : T2Space (ℝ ⊗[ℚ] (Bool → G.L)) := (doubled G).hausdorff
  let := (doubled G).model.metricSpace
  let := G.model.metricSpace
  let v : Bool → (doubled G).model.Space → G.model.Space := Joint.view (fun _ : Bool => G)
  have hl (i : Bool) : LipschitzWith (pairLip d) (v i) := by
    exact productProjection_lipschitz (fun _ : Bool => G.model) i
  have hprod : LipschitzWith (A.lipBound * pairLip d + B.lipBound * pairLip d)
      T.observable := by
    rw [funext hobs]
    exact cross_lip (A.lipschitz.comp (hl false)) (B.lipschitz.comp (hl true))
      (fun x => (A.norm_le _).trans (by exact_mod_cast ha))
      (fun x => (B.norm_le _).trans (by exact_mod_cast hb))
  let S : Nil (doubled G) := {
    orbit := T.orbit
    observable := T.observable
    normBound := 1
    norm_le := fun z => (T.norm_le z).trans (by exact_mod_cast ht)
    lipBound := A.lipBound * pairLip d + B.lipBound * pairLip d
    lipschitz := hprod }
  refine ⟨S,⟨?_,?_⟩,rfl,rfl,fun _ => rfl⟩
  · exact GeometryComplexityLE.mono _ (square_geometry (G:=G)
      (fun _ : Bool => G.model) (by linarith : 1 ≤ p) (fun _ => hA.1)) (by linarith)
  · apply (log_le_iff_le_exp (by positivity)).mpr
    exact pair_observable hp (by linarith [Niltest.observable_budget hA,A.normBound.coe_nonneg])
      (by linarith [Niltest.observable_budget hB,B.normBound.coe_nonneg]) (pairLip_le hp hA.1.1)

end LastBlock

end
end AffineElliott
end
