module

public import AffineElliott.PowerGeometry
public import AffineElliott.PowerCriterion

/-! # A common obstruction from the symmetric two-step graph -/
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
variable {D : Scene} {α : Type} [Fintype α]
    {E : Lift.Edges α} {z : α → ℕ} {f : α → Word} {T : α → Nil G}
open Chowla.PrimeTwist.Spectrum ErdosGRH
open Chowla.Ladder (R)
variable {a b B C κ τ : ℝ} {j : ℕ}

theorem all_geometry_rates (hGRH : DirichletLNonvanishingRightOfHalf)
    (hb : 1000000 ≤ b) (hτ : 0 < τ) (d A : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ α : ℝ, 0 < α → α ≤ κ →
    ∀ᶠ D in scenes a b B C j, ∀ r ≤ d, PowerGeometry D r A (α*R D.x) (τ*R D.x) := by
  have he (r : ℕ) := graph_geometry (a:=a) (B:=B) (C:=C) (j:=j) hb hτ r A
    (eventually_frequent.{0,0} hGRH r A (Lift.Poly.normalization.{0,0} hGRH r A _))
  induction d with
  | zero =>
    obtain ⟨κ,hκ,hg⟩ := he 0
    refine ⟨κ,hκ,fun α hα ha => ?_⟩
    filter_upwards [hg α hα ha] with D h
    intro r hr
    rwa [Nat.eq_zero_of_le_zero hr]
  | succ d ih =>
    obtain ⟨κ,hκ,hg⟩ := he (d+1)
    obtain ⟨δ,hδ,hi⟩ := ih
    refine ⟨min κ δ,lt_min hκ hδ,fun α hα ha => ?_⟩
    filter_upwards [hg α hα (ha.trans (min_le_left ..)),hi α hα (ha.trans (min_le_right ..))]
      with D h h'
    intro r hr
    rcases Nat.eq_or_lt_of_le hr with rfl|hr
    · exact h
    exact h' _ (Nat.le_of_lt_succ hr)

theorem FrameSize.mono {p q : ℝ} {F : Frame G.L d}
    (h : FrameSize F G.model.basis p) (hpq : p ≤ q) :
    FrameSize F G.model.basis q :=
  ⟨fun i j => (h.horizontal i j).trans hpq,fun i => (h.scalar i).trans hpq,
    fun i j => (h.bracket i j).trans (exp_le_exp.mpr hpq)⟩

theorem pull_symmetry {p q t : ℝ} {F : Frame G.L d}
    (hzero : 0 ≤ q) (hpq : p ≤ q) (hqr : q ≤ r) (hr : 1 ≤ r)
    (ht : (pullDegree d:ℝ)*r ≤ t) (hrt : r ≤ t) (hcut : 2*exp r ≤ exp t)
    (hF : FrameSize F G.model.basis p) (hg : PowerGeometry D F.k (2*s) q r)
    (hs : LinearSymmetry D G z f T E F q) :
    Obstruction D G z T (2*s) t := by
  obtain ⟨φ,hφ,_,b,hb,hb',σ,E',_,hgraph,he⟩ := hs
  obtain ⟨S,a,m,hS,ha,ha',hm,hm',hE⟩ :=
    hg (Fintype.card_fin F.k) hgraph hb hb' (hF.mono hpq).bracket he
  obtain ⟨o,V,hV,hcard,hside⟩ := cut_choice S σ
  let ψ : G.L ≃ₗ⁅ℚ⁆ G.L := if o then φ else .refl
  refine ⟨F.pullAlong m ψ,F.pullAlong_ne m ψ hm,F.pullAlong_horizontal m ψ,
    fun i => ((hF.mono (hpq.trans hqr)).pull hr (φ:=ψ) (fun l k =>
      (frame_transport hzero hφ o l k).trans hqr) m hm' i).trans ht,V,?_,?_⟩
  · have h₁ : (S.card : ℝ) ≤ 2 * V.card := by exact_mod_cast hcard
    refine hS.trans ((mul_le_mul_of_nonneg_left h₁ (exp_pos _).le).trans ?_)
    rw [← mul_assoc, mul_comm _ 2]
    exact mul_le_mul_of_nonneg_right hcut (Nat.cast_nonneg _)
  · intro i hi
    obtain ⟨P,hP⟩ := hE i (hV hi)
    rw [hside i hi] at hP
    exact (pull_vertex (φ := ψ) (T i) m ha ha' hP).mono (exp_le_exp.mpr hrt)

end LastBlock

end
end AffineElliott
end
