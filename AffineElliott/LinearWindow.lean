module

public import AffineElliott.FrameProbes
public import Chowla.Subdirect.Linked

/-! # Polynomial bounds for the projected slow factors -/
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

def linearSlow (d : ℕ) (r : ℝ) := (d:ℝ) * (exp r * exp ((probeDegree d:ℝ)*r))
def linearWindow (s d : ℕ) (r : ℝ) := ((s:ℝ)+1) * (linearSlow d r * 2^s)
def windowLoss (d : ℕ) : ℝ := (probeDegree d:ℝ) + 4

theorem linearWindow_nonneg (s d : ℕ) (r : ℝ) : 0 ≤ linearWindow s d r := by
  unfold linearWindow linearSlow; positivity

theorem slow_linear (F : Frame G.L d) (φ : G.L ≃ₗ⁅ℚ⁆ G.L) {g : JointPath G} (hH : 0 < H)
    (hE : (square G).filtration.PolynomialSlowBound (square G).basis wt (fun _ => H)
      (exp r) g) (hr : 1 ≤ r) (hF : FrameSize F G.model.basis r)
    (hφ : ∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ r)
    (i : Bool) {t : ℝ} (ht : |t-b| ≤ 2*H) :
    (slow F φ i g b).SmallAt t (linearWindow s d r) := by
  have h (j : Option (Fin F.k)) (n : ℕ) :
      |values F φ i g j n| * H^n ≤ linearSlow d r :=
    realForm_scaled _ (hF.probe hr (frame_transport (zero_le_one.trans hr) hφ i) j) (by positivity)
      (fun a => proj_slow hH hE i a n)
  have hv (j) : |(shifted s b (values F φ i g j)).eval t| ≤ linearWindow s d r := by
    rw [show (shifted s b (values F φ i g j)).eval t = _ from
      shifted_eval _ _ _ (RingHom.id ℝ) _]
    exact shifted_value_bound hH (by unfold linearSlow; positivity) (h j) ht
  exact ⟨fun j => hv (some j),hv none⟩

theorem linear_window (_hr : 1 ≤ r) (hs : (s:ℝ) ≤ r) (hd : (d:ℝ) ≤ r) :
    linearWindow s d r ≤ exp (windowLoss d*r) := by
  have h₂ : (2:ℝ)^s ≤ exp r := by
    apply (pow_le_pow_left₀ (by norm_num) (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) s).trans
    rw [←exp_natCast_mul,mul_one]; exact exp_le_exp.mpr hs
  have h₀ := add_one_le_exp r
  have h₁ : (s:ℝ)+1 ≤ exp r := by linarith
  have h₃ : (d:ℝ) ≤ exp r := by linarith
  apply (mul_le_mul h₁ (mul_le_mul (mul_le_mul_of_nonneg_right h₃
    (by positivity : 0 ≤ exp r * exp ((probeDegree d:ℝ)*r))) h₂ (by positivity)
      (by positivity)) (by positivity) (exp_pos _).le).trans
  simp only [←exp_add]
  apply exp_le_exp.mpr
  unfold windowLoss
  linarith

theorem linear_smooth {k : ℕ} (hr : 1 ≤ r) (hs : (s:ℝ) ≤ r) (hd : (d:ℝ) ≤ r)
    (hk : k ≤ d) (hw : (4+2*windowLoss d)*r ≤ w) :
    2*linearWindow s d r + (Fintype.card (Fin k):ℝ)^2 * exp r *
      (linearWindow s d r)^2 ≤ exp w := by
  have hK := linear_window hr hs hd
  have h₁ := add_one_le_exp r
  have h₂ : 2 ≤ exp r := by linarith
  have hk' : (Fintype.card (Fin k):ℝ) ≤ exp r := by
    rw [Fintype.card_fin]; exact (Nat.cast_le.mpr hk).trans (by linarith)
  have ha : 2*linearWindow s d r ≤ exp ((3+2*windowLoss d)*r) := by
    apply (mul_le_mul h₂ hK (linearWindow_nonneg ..) (exp_pos _).le).trans
    rw [←exp_add,exp_le_exp]
    linarith [mul_nonneg (show 0 ≤ windowLoss d by unfold windowLoss; positivity)
      (zero_le_one.trans hr)]
  have hb : (Fintype.card (Fin k):ℝ)^2 * exp r * (linearWindow s d r)^2 ≤
      exp ((3+2*windowLoss d)*r) := by
    apply (mul_le_mul (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hk' 2) (exp_pos _).le)
      (pow_le_pow_left₀ (linearWindow_nonneg ..) hK 2) (by positivity) (by positivity)).trans
    simp only [sq,←exp_add]
    exact exp_le_exp.mpr (by linarith)
  apply (add_le_add ha hb).trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp]
  linarith

end LastBlock

end
end AffineElliott
end
