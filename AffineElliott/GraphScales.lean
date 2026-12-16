module

public import AffineElliott.GraphDescent

/-! # Fitting the descent costs into an arbitrarily small positive exponent -/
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

theorem CentralData.mono (h : CentralData D s d p) (hpq : p ≤ q) :
    CentralData D s d q := by
  obtain ⟨G,ho,hna,hz,V,f,E,hd,hb,hV,hg⟩ := h
  have ht := pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr hpq) 3
  refine ⟨G,ho,hna,hz,V,f,E,?_,hb,hV.trans (mul_le_mul_of_nonneg_right ht
    (Nat.cast_nonneg _)),graph_mono hg (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr hpq) _))⟩
  intro i
  obtain ⟨⟨t,hn,hc⟩,hl⟩ := hd i
  exact ⟨⟨t,hn.mono hpq,hc⟩,hl.mono ht⟩

theorem graph_window (w : D.Window a b B C) (hb : 1000000 ≤ b)
    (hp : p ≤ R D.x) :
    D.Q^5*exp p ≤ D.h ∧ exp p ≤ D.U.card := by
  have hq := w.Q_two
  have hR : R D.x ≤ log D.Q := by
    linarith [mul_le_mul_of_nonneg_right hb (zero_le_one.trans w.scale),w.lowerQ,w.scale]
  have he := (exp_le_exp.mpr (hp.trans hR)).trans_eq (exp_log w.Q_pos)
  refine ⟨le_trans ?_ w.long,(exp_le_exp.mpr hp).trans (count_outer w hb)⟩
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (D.Q:ℝ)^5)).trans (by
    rw [←pow_succ]; exact pow_le_pow_right₀ (by linarith) (by decide))

theorem graph_descent_rate (hb : 1000000 ≤ b)
    (hs : 2 ≤ s) (hc : 16 ≤ c) (hp : PairRate s d c)
    (hq : ProjectionRate (scenes a b B C j) s d) (hγ : 0 < γ) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ D in scenes a b B C j, CentralData D s d (α*R D.x) →
      ∃ e < d, CommonPeak D (Horizontal.step s (2*s)) e (γ*R D.x) := by
  let A := max 1 (horizontalLoss s d (2*s))
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left ..)
  have hτ := div_pos hγ hA
  obtain ⟨κ,hκ,hpr⟩ := hq _ hτ
  let B' := max 1 (graphLoss s d c)
  have hB' : 0 < B' := zero_lt_one.trans_le (le_max_left ..)
  let α := min 1 (min κ (γ/A)) / B'
  have hα : 0 < α := by unfold α; positivity
  have hl : graphLoss s d c * α ≤ min 1 (min κ (γ/A)) := by
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hα.le).trans_eq
      (mul_div_cancel₀ _ hB'.ne')
  refine ⟨α,hα,?_⟩
  filter_upwards [window,scene_scale,hpr,
    (rad_tendsto.const_mul_atTop hα).eventually_ge_atTop 1,
    ((power_large hα).comp large_x).eventually_ge_atTop 32,
    (Q_tendsto (by linarith : 0 < b)).eventually_gt_atTop
      (32 * Lift.Poly.interpolation s)] with D hw hd hpj h1 ht h2
  have hR := zero_le_one.trans hw.1.scale
  have hle : graphLoss s d c * (α * R D.x) ≤ min 1 (min κ (γ/A)) * R D.x := by
    rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hl hR
  have he := hle.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hR)
  have hm : graphLoss s d c * (α * R D.x) ≤ R D.x :=
    hle.trans ((mul_le_mul_of_nonneg_right (min_le_left ..) hR).trans_eq (one_mul _))
  have hh := graph_window hw.1 hb hm
  apply graph_descent hs hp hpj hc h1
    (he.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hR))
    (he.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hR)) _
    hw.1.h_pos hd.ypos ht h2 (by linarith [hw.1.Q_two]) hh.1 hh.2
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (le_max_right ..) hτ.le).trans_eq
      (mul_div_cancel₀ _ hA.ne')) hR

end LastBlock

end
end AffineElliott
end
