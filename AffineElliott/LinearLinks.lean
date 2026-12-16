module

public import AffineElliott.PowerAligned
public import AffineElliott.CommonObstruction
public import Chowla.Terminal.Clean

/-! # Rational identifications on the surviving edges -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Terminal Chowla.Direct Chowla.StepDrop Chowla.Pair
open Chowla.PrimeTwist.Spectrum Chowla.Forbidden
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Module
open scoped TensorProduct
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff
variable {s d : ℕ} {G : Geometry s d} {p : ℝ}

open Chowla.Levels Chowla.MarkedGraph
open Chowla.Lift (Edges)
variable {D : Scene} {q r : ℝ} {ι : Type*}
  {E : Edges ι} {z : ι → ℕ} {f : ι → Word} {T : ι → Nil G}

def EdgeComparison (D : Scene) (G : Geometry s d) (z : ι → ℕ)
    (T : ι → Nil G) (E : Edges ι) (r : ℝ) : Prop :=
  ∀ ⦃i n p q⦄, (p,q) ∈ E i n →
    Compared G D.h (z i) (z n) p q (T i) (T n) (width D.h D.Q) r

def LinearLink (G : Geometry s d) (h u v p q : ℕ) (A T : Nil G) (H r : ℝ) : Prop :=
  ∃ b : ℕ, u ≤ q*b ∧ q*b < u+h ∧ v ≤ p*b ∧ p*b < v+h ∧
    ∃ (K : LieSubalgebra ℚ (Bool → G.L)) (g : JointPath G),
      Split (square G) g K H r ∧ Aligned G g false b q A ∧ Aligned G g true b p T ∧
      ∃ φ : G.L ≃ₗ⁅ℚ⁆ G.L, Identifies K φ ∧
        (∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ r) ∧
        (∀ i j, rationalLogHeight (G.model.basis.repr (φ.symm (G.model.basis i)) j) ≤ r)

def LinearLinks {ι : Type*} (D : Scene) (G : Geometry s d)
    (z : ι → ℕ) (T : ι → Nil G) (E : Lift.Edges ι) (r : ℝ) : Prop :=
  ∀ ⦃i n p q⦄, (p,q) ∈ E i n →
    LinearLink G D.h (z i) (z n) p q (T i) (T n) (MarkedGraph.width D.h D.Q)
      r


def linkLoss (s d : ℕ) := alignLoss s d + (mapDegree d:ℝ)

theorem link_min (s d : ℕ) : 1 ≤ linkLoss s d := by
  unfold linkLoss
  linarith [align_min s d,Nat.cast_nonneg (α:=ℝ) (mapDegree d),
    Nat.cast_nonneg (α:=ℝ) (formDegree d)]

theorem identify_edges [Fintype ι] (hs : 1 ≤ s) (hh : 0 < D.h)
    (hr : 1 ≤ r) (hgeom : G.model.GeometryComplexityLE r)
    (hcent : finrank ℚ (LieAlgebra.center ℚ G.L) = 1)
    (hq : linkLoss s d*r ≤ q)
    (hg : Graph E z f D.U D.X D.h D.Q (1/exp p))
    (hsafe : Safe E z T s D.h (exp q) D.Q)
    (h : EdgeComparison D G z T E r) : LinearLinks D G z T E q := by
  have hr' := zero_le_one.trans hr
  have he := mul_le_mul_of_nonneg_right (align_min s d) hr'
  have hf := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (formDegree d)) hr'
  have hm := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (mapDegree d)) hr'
  unfold linkLoss at hq
  have hal : alignLoss s d*r ≤ q := by linarith
  have hmap : (mapDegree d:ℝ)*r ≤ q := by linarith
  intro i j p₀ q₀ hij
  obtain ⟨t,hi,hi',hj,hj',K,g,hK,hE,hsplit,ha,hb⟩ := h hij
  rcases fixed_pair G hcent hr hgeom hK hE with
    ⟨o,χ,hχ,hhor,hχ',ho⟩ | ⟨φ,hφ,hφ₁,hφ₂⟩
  · exfalso
    have hmem : χ ∈ forms G.model.basis ⌊exp q⌋₊ := by
      rw [mem_forms_exp]
      exact ⟨hχ,hhor,fun j => (hχ' j).trans (by linarith)⟩
    obtain ⟨hp₁,hq₁⟩ := hg.positions.labels hij
    have hQ := hg.positions.qpos
    cases o
    · have hv := fixed_aligned (G:=G) (i:=false) hs hr hQ
        (hg.positions.band q₀ hq₁).1 hh hi hi' hhor hχ' ho hsplit ha
      exact (hsafe hij χ hmem).1 (Forbidden.Approx.mono hv (exp_le_exp.mpr hal))
    · have hv := fixed_aligned (G:=G) (i:=true) hs hr hQ
        (hg.positions.band p₀ hp₁).1 hh hj hj' hhor hχ' ho hsplit hb
      exact (hsafe hij χ hmem).2 (Forbidden.Approx.mono hv (exp_le_exp.mpr hal))
  · have hQ := hg.positions.qpos
    have hw : 0 < width D.h D.Q := by unfold width; positivity
    exact ⟨t,hi,hi',hj,hj',K,g,hsplit.mono _ hw (by linarith),ha,hb,φ,hφ,
      fun i j => (hφ₁ i j).trans hmap,fun i j => (hφ₂ i j).trans hmap⟩

end LastBlock

end
end AffineElliott
end
