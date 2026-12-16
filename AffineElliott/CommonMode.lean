module

public import AffineElliott.PowerModes
public import AffineElliott.FixedCenter
public import AffineElliott.FixedDescent

/-! # A single central frequency at fixed power cost -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Direct Chowla.Terminal Chowla.Vertical Chowla.LocalLift
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open scoped TensorProduct BigOperators NNReal
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff
variable {s d r : ℕ} {G : Geometry s d} {D : Scene} {p q : ℝ}

def modeLoss (d : ℕ) : ℝ := 6 + d + (capDegree d:ℝ) + modeDegree d

theorem modeLoss_le (d : ℕ) : 2+(d:ℝ) ≤ modeLoss d := by
  unfold modeLoss
  linarith [Nat.cast_nonneg (α:=ℝ) (capDegree d),Nat.cast_nonneg (α:=ℝ) (modeDegree d)]

theorem common_mode (hd : 0 < D.h) (hy : 0 < D.Y)
    (h : D.Many (exp p) (NativeTest G D.h p)) (hp : 3 ≤ p)
    (hG : G.model.GeometryComplexityLE p)
    (hr : r ≤ d) (v : Fin r → G.L) (hz : ∀ i (w : G.L), ⁅v i,w⁆ = 0)
    (hv : ∀ i a, rationalLogHeight (G.model.basis.repr (v i) a) ≤ p)
    (hq : modeLoss d * p ≤ q) :
    ∃ k : Fin r → ℤ, (∀ i, |(k i:ℝ)| ≤ exp q) ∧ D.Many (exp q)
      (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Mode G v k t) := by
  have hp' : 0 ≤ p := by linarith
  have h₀ : 4 ≤ exp p := by linarith [Real.add_one_le_exp p]
  have h₁ : 1 ≤ exp p := by linarith
  obtain ⟨J,inst,ν,hcard,hheight,hops⟩ := uniform_modes le_rfl hr h₀ hG v hz hv
  have hl : p+1 ≤ q := le_trans (by
    nlinarith only [modeLoss_le d,hp,hp',mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hp']) hq
  have hcost : 2 * exp p * (exp p ^ modeDegree d) ≤ exp q := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ exp p) (exp_pos _).le) (by positivity)) ?_
    rw [←exp_natCast_mul,←exp_add,←exp_add,exp_le_exp]
    unfold modeLoss at hq
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hp',
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (capDegree d)) hp']
  have hpq : p ≤ q := by linarith
  suffices h' : ∃ j, D.Many (exp q)
      (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Mode G v (ν j) t) by
    obtain ⟨j,hj⟩ := h'
    refine ⟨ν j,fun i => (hheight j i).trans ?_,hj⟩
    rw [← exp_natCast_mul,exp_le_exp]
    unfold modeLoss at hq
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hp',
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (modeDegree d)) hp']
  apply many_component hd hy h (exp_le_exp.mpr hpq) hpq (by positivity) hcard hcost
    (fun j => Mode G v (ν j))
  intro t ht ht₁
  obtain ⟨U,hu,he⟩ := hops t ht ht₁
  refine ⟨U,fun j => ⟨(hu j).1.mono hl,(hu j).2⟩,fun x => (he x).trans ?_⟩
  exact div_le_div_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (le_self_pow₀ h₁ (by decide : 3 ≠ (0:ℕ))) (by norm_num)))
    (by norm_num)

end LastBlock

end
end AffineElliott
end
