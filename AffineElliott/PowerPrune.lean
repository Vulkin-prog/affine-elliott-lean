module

public import AffineElliott.LinearLinks
public import Chowla.Forbidden.Scene

/-! # Obstruction or many rationally linked edges at fixed power cost -/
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


open Chowla.Lift

private lemma long_window {A : ℕ} {T Q h : ℝ}
    (hT : 1 ≤ T) (hq : 32 * Poly.interpolation A < Q) (hh : Q^5*T ≤ h) :
    (2*Q)^4 * max 1 (Poly.interpolation A * (2*T)) < h := by
  have hi := Poly.interpolation_ge A
  have hq' : 0 < Q := by linarith
  have ht' : 0 < T := zero_lt_one.trans_le hT
  rw [max_eq_right (one_le_mul_of_one_le_of_one_le hi (by linarith : 1 ≤ 2*T))]
  apply lt_of_lt_of_le _ hh
  linarith only [mul_lt_mul_of_pos_right hq (show 0 < Q^4*T by positivity)]

private lemma numerical {T T' N : ℝ} (d : ℕ) (hT : 32 ≤ T)
    (hN : T^(3*d+4) ≤ N) (hT' : T^(3*d+4) ≤ T') :
    32*(labelBound d ⌊T⌋₊ : ℝ) ≤ 1/T*N ∧
    16*(formBound d ⌊T⌋₊ : ℝ)*T ≤ T' ∧ 1/T' ≤ 1/T/2 := by
  have ht : 0 < T := by linarith
  have ht' := (pow_pos ht _).trans_le hT'
  have h₁ : 1 ≤ T := by linarith
  refine ⟨?_,?_,?_⟩
  · rw [one_div,inv_mul_eq_div,le_div_iff₀ ht]
    calc
      _ ≤ T * T^(3*d+2) * T := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul hT
          (labelBound_le (by linarith) (Nat.floor_le ht.le)) (by positivity) ht.le) ht.le
      _ = T^(3*d+4) := by rw [pow_add,pow_add]; ring
      _ ≤ _ := hN
  · calc
      _ ≤ T*T^(3*d)*T := mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) (formBound_le (by linarith) (Nat.floor_le ht.le))
          (by positivity) ht.le) ht.le
      _ = T^(3*d+2) := by rw [pow_add]; ring
      _ ≤ _ := (pow_le_pow_right₀ h₁ (by omega : 3*d+2 ≤ 3*d+4)).trans hT'
  · have h₂ : 2*T ≤ T' :=
      (show 2*T ≤ T^2 by nlinarith).trans
        ((pow_le_pow_right₀ h₁ (by omega : 2 ≤ 3*d+4)).trans hT')
    field_simp
    linarith

def pruneLoss (d : ℕ) := (↑(3*d+4):ℝ)

theorem prune_min (d : ℕ) : 1 ≤ pruneLoss d := by unfold pruneLoss; norm_cast; omega

theorem finite_prune [Fintype ι] (hs : 1 ≤ s) (hh : 0 < D.h)
    (hr : 1 ≤ r) (hgeom : G.model.GeometryComplexityLE r)
    (hcent : finrank ℚ (LieAlgebra.center ℚ G.L) = 1)
    (hq : linkLoss s d*r ≤ q) (hpq : p ≤ q)
    (hT : 32 ≤ exp q) (hw : 32 * Poly.interpolation s < D.Q)
    (hlong : D.Q^5*exp q ≤ D.h) (hN : (exp q)^(3*d+4) ≤ D.U.card)
    (hg : Graph E z f D.U D.X D.h D.Q (1/exp p))
    (h : EdgeComparison D G z T E r) :
    Obstruction D G z T s (pruneLoss d*q) ∨
      ∃ E' : Edges ι, E' ≤ E ∧
        Graph E' z f D.U D.X D.h D.Q (1/exp (pruneLoss d*q)) ∧
        LinearLinks D G z T E' q := by
  have ht := exp_pos q
  have hq₀ : 1 ≤ q := (one_le_mul_of_one_le_of_one_le (link_min s d) hr).trans hq
  have hq' : q ≤ pruneLoss d*q := le_mul_of_one_le_left (by linarith) (prune_min d)
  have hn := numerical d hT hN (T' := exp (pruneLoss d*q))
    (by unfold pruneLoss; rw [exp_natCast_mul])
  have hg₀ := graph_mono hg (one_div_le_one_div_of_le (exp_pos p) (exp_le_exp.mpr hpq))
  rcases Forbidden.native hg₀ (by positivity) T ht.le
      (long_window (by linarith) hw hlong) hn.1 with
    ⟨χ,hχ,V,hv,hV⟩ | ⟨E',hsu,hg',he⟩
  · obtain ⟨hχ₀,hχ₁,hχ₂⟩ := mem_forms_exp.mp hχ
    refine .inl ⟨χ,hχ₀,hχ₁,fun i => (hχ₂ i).trans hq',V,?_,
      fun i hi => (hV i hi).mono (exp_le_exp.mpr hq')⟩
    change 1 / exp q * D.Y < _ at hv
    rw [one_div,inv_mul_eq_div,div_lt_iff₀ ht] at hv
    exact hv.le.trans (by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hn.2.1 (by positivity))
  have hg'' := graph_mono hg' hn.2.2
  exact .inr ⟨E',hsu,hg'',identify_edges hs hh hr hgeom hcent hq hg'' he
    (fun _ _ _ _ hm => h (hsu _ _ hm))⟩

end LastBlock

end
end AffineElliott
end
