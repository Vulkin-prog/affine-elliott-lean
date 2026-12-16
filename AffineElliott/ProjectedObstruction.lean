module

public import AffineElliott.PullSymmetry

/-! # Finite projection from links to a horizontal obstruction -/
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
open Chowla.Ladder (R)
open ErdosGRH
variable {D : Scene} {p q u t v a B C τ : ℝ} {j : ℕ}

theorem project_with_budgets (hs : 2 ≤ s) (hh : 0 < D.h) (hu : 0 < D.U.card)
    (hr : 1 ≤ r) (hrp : r ≤ p) (hp : (frameDegree d:ℝ)*r ≤ p) (hsp : (s:ℝ) ≤ p)
    (hdp : (d:ℝ) ≤ p) (hw : projectionLoss d*p ≤ w) (hwu : w ≤ u)
    (h₆ : 6 ≤ exp u) (hrev : Lift.Poly.reverseCost (2*s) 1 ≤ exp u)
    (hsmooth : dilationCost (2*s)*exp w ≤ exp u) (hq : paletteLoss d*u ≤ q)
    (hqv : q ≤ v) (hv : (pullDegree d:ℝ)*v ≤ t) (hvt : v ≤ t)
    (hcut : 2*exp v ≤ exp t)
    (hgeo : ∀ k ≤ d, PowerGeometry D k (2*s) q v) :
    ProjectAt D s d r t := by
  intro G ι _ E z f T hna hgeom hg hl
  have hpw := (le_mul_of_one_le_left (zero_le_one.trans (hr.trans hrp))
    (projection_min d)).trans hw
  have h₁ := hr.trans (hrp.trans (hpw.trans hwu))
  have huq := (le_mul_of_one_le_left (zero_le_one.trans h₁)
    (le_trans (by norm_num) (palette_min d))).trans hq
  obtain ⟨F,hF⟩ := frame_two G.model.filtration.lowerCentralSeries_eq_bot hna
    hr hp hgeom.2.2.1
  have hsym : LinearSymmetry D G z f T E F q := by
    apply symmetric_projection F hg hu hh (hrp.trans (hpw.trans hwu)) hwu
      h₁ h₆ hrev hq hsmooth
    intro i n l k h
    exact ((hl.mono hh (Nat.cast_pos.mp hg.positions.qpos) hrp) h).raw F hF
      hh hg.positions.qpos (hg.positions.band k (hg.positions.labels h).2).1 hs hsp hdp hw
  exact pull_symmetry (zero_le_one.trans (h₁.trans huq)) (hpw.trans (hwu.trans huq))
    hqv (h₁.trans (huq.trans hqv)) hv hvt hcut hF (hgeo _ F.hk.le) hsym

def frameLoss (d : ℕ) : ℝ := max 1 (frameDegree d:ℝ)

def projectLoss (d : ℕ) : ℝ :=
  paletteLoss d * (2*(projectionLoss d * frameLoss d))

def pullLoss (d : ℕ) : ℝ := max 2 (pullDegree d:ℝ)

theorem frame_min (d : ℕ) : 1 ≤ frameLoss d := le_max_left ..
theorem project_pos (d : ℕ) : 0 < projectLoss d := by
  have hp : 0 < paletteLoss d := (by norm_num : (0:ℝ) < 2).trans_le (palette_min d)
  have hq := zero_lt_one.trans_le (projection_min d)
  have hr := zero_lt_one.trans_le (frame_min d)
  unfold projectLoss; positivity

theorem project_rate_constants (hs : 2 ≤ s) (hh : 0 < D.h) (hu : 0 < D.U.card)
    (hr : 1 ≤ r) (hsr : (s:ℝ) ≤ r) (hdr : (d:ℝ) ≤ r)
    (h₆ : 6 ≤ exp r) (hrev : Lift.Poly.reverseCost (2*s) 1 ≤ exp r)
    (hdil : dilationCost (2*s) ≤ exp r)
    (hq : projectLoss d*r ≤ q) (hqv : q ≤ v) (hv : pullLoss d*v ≤ t)
    (hgeo : ∀ k ≤ d, PowerGeometry D k (2*s) q v) :
    ProjectAt D s d r t := by
  let p := frameLoss d*r
  let w := projectionLoss d*p
  have hrp : r ≤ p := le_mul_of_one_le_left (zero_le_one.trans hr) (frame_min d)
  have hpw : p ≤ w := le_mul_of_one_le_left (zero_le_one.trans (hr.trans hrp)) (projection_min d)
  have hw₀ : 0 ≤ w := zero_le_one.trans (hr.trans (hrp.trans hpw))
  have hqu : paletteLoss d*(2*w) ≤ q := by
    unfold projectLoss at hq
    simp only [mul_assoc] at hq
    exact hq
  have hwu : w ≤ 2*w := by linarith
  have heu := exp_le_exp.mpr (hrp.trans (hpw.trans hwu))
  have hwv : w ≤ v := hwu.trans ((le_mul_of_one_le_left (hw₀.trans hwu)
    (le_trans (by norm_num) (palette_min d))).trans (hqu.trans hqv))
  have hvt : 2*v ≤ t :=
    (mul_le_mul_of_nonneg_right (le_max_left ..) (hw₀.trans hwv)).trans hv
  intro G ι _ E z f T hna hgeom hg hl
  refine project_with_budgets hs hh hu hr hrp
    (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hr))
    (hsr.trans hrp) (hdr.trans hrp) (le_refl w) hwu (h₆.trans heu) (hrev.trans heu) ?_
    hqu hqv ((mul_le_mul_of_nonneg_right (le_max_right ..) (hw₀.trans hwv)).trans hv)
    (by linarith) ?_ hgeo T hna hgeom hg hl
  · apply (mul_le_mul_of_nonneg_right hdil (exp_pos _).le).trans
    rw [←exp_add,exp_le_exp]; linarith
  · apply (mul_le_mul_of_nonneg_right ((by linarith : 2 ≤ exp r).trans
      (exp_le_exp.mpr (hrp.trans (hpw.trans hwv)))) (exp_pos _).le).trans
    rw [←exp_add,exp_le_exp]; linarith

end LastBlock

end
end AffineElliott
end
