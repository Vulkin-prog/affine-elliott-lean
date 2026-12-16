module

public import AffineElliott.PruneScale

/-! # From two quantitative inputs to descent on a single central graph -/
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

open FH
open Chowla.Ladder (R)
variable {a b B C α β γ τ κ c : ℝ} {j m : ℕ}

/-- The same input bound on geometry and on inverse graph density.
The approximation in the output has degree at most twice the step. -/
def ProjectAt (D : Scene) (s d : ℕ) (r t : ℝ) : Prop :=
  ∀ {G : Geometry s d} {ι : Type} [Fintype ι]
    {E : Edges ι} {z : ι → ℕ} {f : ι → Word} (T : ι → Nil G),
    (∃ x y : G.L, ⁅x,y⁆ ≠ 0) → G.model.GeometryComplexityLE r →
    Graph E z f D.U D.X D.h D.Q (1/exp r) → LinearLinks D G z T E r →
    Obstruction D G z T (2*s) t

def ProjectionRate (F : Filter Scene) (s d : ℕ) : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ D in F,
    ProjectAt D s d (κ*R D.x) (τ*R D.x)

def CentralData (D : Scene) (s d : ℕ) (p : ℝ) : Prop :=
  ∃ G : Geometry s d, OrderedLayers G ∧
    (¬ ∀ x y : G.L, ⁅x,y⁆ = 0) ∧ finrank ℚ (LieAlgebra.center ℚ G.L) = 1 ∧
    D.Graphical ((exp p)^3) (1/(exp p)^16) (CentralTest G D.h p)

/-- Common budget for the comparison, alignment, labels and edge density. -/
def graphLoss (s d : ℕ) (c : ℝ) : ℝ := pruneLoss d * (linkLoss s d*c)

theorem graph_descent {t v : ℝ} (hs : 2 ≤ s)
    (h : PairRate s d c) (hproj : ProjectAt D s d r t)
    (hc : 16 ≤ c) (hp : 1 ≤ p) (hr : graphLoss s d c*p ≤ r)
    (ht : graphLoss s d c*p ≤ t)
    (hv : horizontalLoss s d (2*s)*t ≤ v)
    (hh : 0 < D.h) (hy : 0 < D.Y)
    (hT : 32 ≤ exp p) (hw : 32 * Lift.Poly.interpolation s < D.Q)
    (hQ : 1 ≤ (D.Q:ℝ)) (hlong : D.Q^5*exp (graphLoss s d c*p) ≤ D.h)
    (hN : exp (graphLoss s d c*p) ≤ D.U.card)
    (hd : CentralData D s d p) :
    ∃ e < d, CommonPeak D (Horizontal.step s (2*s)) e v := by
  obtain ⟨G,ho,hna,hz,V,f,E,hd,hb,hV,hg⟩ := hd
  choose T hn hmode using fun i : V => (hd i).1
  have hne : V.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero] at hV
    exact hy.not_ge hV
  obtain ⟨i,hi⟩ := hne
  have hgeom := (hn ⟨i,hi⟩).complexity.1
  let q := linkLoss s d*(c*p)
  have hq : 16*p ≤ c*p := mul_le_mul_of_nonneg_right hc (by linarith)
  have hq₀ : c*p ≤ q := le_mul_of_one_le_left (by linarith) (link_min s d)
  have he : graphLoss s d c*p = pruneLoss d*q := by
    unfold graphLoss q; rw [mul_assoc,mul_assoc]
  have hq₁ : q ≤ graphLoss s d c*p := by
    rw [he]; exact le_mul_of_one_le_left (by linarith) (prune_min d)
  have hw' : exp (c*p) ≤ width D.h D.Q := by
    unfold width
    rw [le_div_iff₀ (by linarith : 0 < (D.Q:ℝ)),mul_comm]
    exact le_trans (mul_le_mul (le_self_pow₀ hQ (by decide : 5 ≠ (0:ℕ)))
      (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)) hlong
  have hE := h.compare ho hna hn hmode hp hw' Subtype.val_injective hg
  rw [←exp_natCast_mul,Nat.cast_ofNat] at hg
  have hl : D.Q^5*exp q ≤ D.h :=
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hq₁) (by positivity)).trans hlong
  have hN' : (exp q)^(3*d+4) ≤ D.U.card := by
    rw [←exp_natCast_mul]; rwa [he] at hN
  have hobs : Obstruction D G (fun i : V => i.val) T (2*s) t := by
    rcases finite_prune (by omega) hh (by linarith)
        (GeometryComplexityLE.mono G.model hgeom (by linarith)) hz
        (le_refl q) (hq.trans hq₀)
        (hT.trans (exp_le_exp.mpr (by linarith))) hw hl hN' hg hE with
      hu | ⟨E',_,hg',he'⟩
    · exact (hu.degree (by omega : s ≤ 2*s)).mono (he ▸ ht)
    · push Not at hna
      refine hproj T hna (GeometryComplexityLE.mono G.model hgeom (by linarith))
        (graph_mono hg' (one_div_le_one_div_of_le (exp_pos _) (exp_le_exp.mpr ?_)))
        (he'.mono hh (by exact_mod_cast (zero_lt_one.trans_le hQ)) (by linarith))
      exact he ▸ hr
  apply hobs.drop (f:=f) hb Subtype.val_injective _ _ hy (by linarith) hv
  · intro i
    apply (hd i).2.mono
    rw [←exp_natCast_mul,Nat.cast_ofNat]
    exact exp_le_exp.mpr (by linarith)
  · exact fun i => (hn i).mono (by linarith)

end LastBlock

end
end AffineElliott
end
