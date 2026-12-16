module

public import AffineElliott.LinearWindow
public import AffineElliott.LinearLinks

/-! # Projection of a linked comparison at polynomial cost -/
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

def projectionLoss (d : ℕ) : ℝ :=
  max (2*(1+(commonDegree d:ℝ))) (4+2*windowLoss d)

theorem projection_min (d : ℕ) : 1 ≤ projectionLoss d :=
  le_trans (by linarith [Nat.cast_nonneg (α:=ℝ) (commonDegree d)]) (le_max_left ..)

variable {h u v p q : ℕ} {A T : Nil G} {Q : ℝ}

def LinearProjected (F : Frame G.L d) (h u p q : ℕ) (A T : Nil G) (Q r : ℝ) : Prop :=
  ∃ φ : G.L ≃ₗ⁅ℚ⁆ G.L,
    (∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ r) ∧
    (∀ i j, rationalLogHeight (G.model.basis.repr (φ.symm (G.model.basis i)) j) ≤ r) ∧
    ∃ b₀ : ℕ, 0 < b₀ ∧ (b₀:ℝ) ≤ exp (r) ∧ ∃ c D,
      Nonempty (Lift.Poly.RawEdge F.bracket (2*s) b₀ (horiz F .refl A) (horiz F φ T)
        (vertical F .refl A) (vertical F φ T) p q c D
        (exp (r)) ((u:ℝ)/q) ((h:ℝ)/Q))

theorem LinearLink.raw (hl : LinearLink G h u v p q A T (MarkedGraph.width h Q) r)
    (F : Frame G.L d) (hF : FrameSize F G.model.basis r)
    (hh : 0 < h) (hQ : 0 < Q) (hq : Q ≤ q) (hs : 2 ≤ s)
    (hsr : (s:ℝ) ≤ r) (hd : (d:ℝ) ≤ r) (hw : projectionLoss d*r ≤ w) :
    LinearProjected F h u p q A T Q w := by
  obtain ⟨b,hb,hb',_,_,K,g,hsplit,hA,hT,φ,hid,hφ,hψ⟩ := hl
  obtain ⟨E,y,R,m,rfl,hE,hm,hm',hR,hy⟩ := hsplit
  have hr : 1 ≤ r := (by exact_mod_cast (show 1 ≤ s by omega) : (1:ℝ) ≤ s).trans hsr
  have hr₀ := zero_le_one.trans hr
  have hw' := (le_mul_of_one_le_left hr₀ (projection_min d)).trans hw
  have hH : 0 < MarkedGraph.width h Q := by unfold MarkedGraph.width; positivity
  let n := m * F.common φ G.model.basis
  have hn : 0 < n := Nat.mul_pos hm (F.common_pos _ _)
  have hd' : (n:ℝ)^2 ≤ exp w := by
    unfold n
    rw [Nat.cast_mul]
    apply (pow_le_pow_left₀ (by positivity)
      (mul_le_mul hm' (hF.common hr hφ) (Nat.cast_nonneg _) (exp_pos _).le) 2).trans
    rw [← exp_add,← exp_natCast_mul,exp_le_exp,Nat.cast_ofNat]
    have hc := (mul_le_mul_of_nonneg_right
      (le_max_left (2*(1+(commonDegree d:ℝ))) (4+2*windowLoss d)) hr₀).trans hw
    linarith
  refine ⟨φ,fun i j => (hφ i j).trans hw',fun i j => (hψ i j).trans hw',
    n^2,pow_pos hn _,by rw [Nat.cast_pow]; exact hd',?_⟩
  obtain ⟨P,hP⟩ := right_factors F φ b false hm hR
  obtain ⟨P',hP'⟩ := right_factors F φ b true hm hR
  -- Project before cancelling the middle element. This keeps each
  -- error of degree at most s until a single pair of factors is multiplied.
  have he : Matches F.bracket s n (horiz F .refl A) (horiz F φ T)
      (vertical F .refl A) (vertical F φ T) p q
      (slow F φ false E b) (slow F φ true E b) P P' := by
    intro t
    have h₁ := endpoint (φ := φ) hs hA hP t
    have h₂ := endpoint (φ := φ) hs hT hP' t
    dsimp only at h₁ h₂
    rw [atTime_middle φ hid hy] at h₁
    exact ⟨_,_,h₁.1,h₂.1,h₁.2,h₂.2⟩
  refine he.raw hn ?_
  intro t ht
  have ht' : |t-b| ≤ 2 * MarkedGraph.width h Q :=
    shifted_near hQ hq hb hb' ht
  have h₁ := slow_linear F φ hH hE hr hF hφ false ht'
  have h₂ := slow_linear F φ hH hE hr hF hφ true ht'
  have h₃ := Factors.smooth_small F.bracket _ _ hF.bracket
    (linearWindow_nonneg s d r) h₁ h₂
  have hbnd := linear_smooth hr hsr hd F.hk.le
    ((mul_le_mul_of_nonneg_right (le_max_right ..) hr₀).trans hw)
  exact ⟨fun i => (h₃.1 i).trans hbnd,h₃.2.trans hbnd⟩


end LastBlock

end
end AffineElliott
end
