module

public import AffineElliott.PaletteCost

/-! # Symmetric subgraph at fixed logarithmic cost -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Direct Chowla.StepDrop Chowla.Pair Chowla.Terminal
open Chowla.PrimeTwist.Spectrum Chowla.Subdirect
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module
open scoped TensorProduct
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d b m : ℕ} {G : Geometry s d} {H r w : ℝ}

open Chowla.Bipartition Chowla.Levels Chowla.MarkedGraph
variable {D : Scene} {α : Type*} [Fintype α]
    {E : Lift.Edges α} {z : α → ℕ} {f : α → Word} {T : α → Nil G}

def LinearSymmetry {s d : ℕ} {α : Type*} [Fintype α] (D : Scene) (G : Geometry s d)
    (z : α → ℕ) (f : α → Word) (T : α → Nil G) (E : Lift.Edges α)
    (F : Subdirect.Frame G.L d) (r : ℝ) : Prop :=
  ∃ φ : G.L ≃ₗ⁅ℚ⁆ G.L,
    (∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ r) ∧
    (∀ i j, rationalLogHeight (G.model.basis.repr (φ.symm (G.model.basis i)) j) ≤ r) ∧
    ∃ b : ℕ, 0 < b ∧ (b:ℝ) ≤ exp r ∧
      ∃ σ : α → Bool, ∃ E' : Lift.Edges α, E' ≤ E ∧
        Graph E' z f D.U D.X D.h D.Q (1/exp r) ∧
        Lift.Poly.Raw F.bracket (2*s) b E' (fun i => position D.h (z i))
          (fun i => horiz F (if σ i then φ else .refl) (T i))
          (fun i => vertical F (if σ i then φ else .refl) (T i))
          D.Q (100*(D.h:ℝ)) (exp r)

theorem symmetric_projection {u q : ℝ} (F : Subdirect.Frame G.L d)
    (hg : Graph E z f D.U D.X D.h D.Q (1/exp r)) (hU : 0 < D.U.card)
    (hh : 0 < D.h) (hrq : r ≤ q) (hw : w ≤ q) (hq : 1 ≤ q)
    (h6 : 6 ≤ exp q) (hrev : Lift.Poly.reverseCost (2*s) 1 ≤ exp q) (hpal : paletteLoss d*q ≤ u)
    (hsmooth : dilationCost (2*s)*exp w ≤ exp q)
    (he : ∀ ⦃i n p l⦄, (p,l) ∈ E i n →
      LinearProjected F D.h (z i) p l (T i) (T n) D.Q w) :
    LinearSymmetry D G z f T E F u := by
  let vx (φ : G.L ≃ₗ⁅ℚ⁆ G.L) (u : Bool) (i : α) :=
    horiz F (if u then φ else .refl) (T i)
  let zx (φ : G.L ≃ₗ⁅ℚ⁆ G.L) (u : Bool) (i : α) :=
    vertical F (if u then φ else .refl) (T i)
  let t := exp q
  have h₁ : w ≤ q := hw
  have h₂ : ∀ ⦃i n p l⦄, (p,l) ∈ E i n →
      ∃ φ b, (φ,b) ∈ palette G.model.basis q ∧
        DirectedEdge F.bracket (2*s) b (vx φ) (zx φ) (fun i => position D.h (z i))
          D.Q (100*(D.h:ℝ)) t i n p l := by
    intro i n p l hpq
    obtain ⟨φ,hφ,hψ,b,hb,hb',c,W,⟨e⟩⟩ := he hpq
    have hmem : (φ,b) ∈ palette G.model.basis q :=
      mem_palette.mpr ⟨⟨fun i j => (hφ i j).trans h₁,fun i j => (hψ i j).trans h₁⟩,hb,
        hb'.trans (exp_le_exp.mpr hw)⟩
    exact ⟨φ,b,hmem,c,W,⟨widen (h := D.h) (u := z i) (Q := (D.Q:ℝ)) e hh hg.positions.qpos (exp_pos _).le hsmooth⟩⟩
  have hm : exp r ≤ t := exp_le_exp.mpr hrq
  have hg' := graph_mono hg (one_div_le_one_div_of_le (exp_pos _) hm)
  obtain ⟨φ,b,hb,σ,E',hs,hg'',hr'⟩ :=
    palette_select (v := vx) (w := zx) G.model.basis hq h6 hrev hpal hg' hU
      (by positivity : 0 < 100*(D.h:ℝ)) h₂
  obtain ⟨⟨hφ,hψ⟩,hb,hb'⟩ := mem_palette.mp hb
  have hl : q ≤ u := (le_mul_of_one_le_left (zero_le_one.trans hq)
    (le_trans (by norm_num) (palette_min d))).trans hpal
  refine ⟨φ,fun i j => (hφ i j).trans hl,fun i j => (hψ i j).trans hl,b,hb,
    hb'.trans (exp_le_exp.mpr hl),σ,E',hs,hg'',?_⟩
  intro i n p l pq
  exact hr' pq

end LastBlock

end
end AffineElliott
end
