module

public import AffineElliott.AxisVariation
public import Chowla.Freeze.Progression

/-! # A short progression with no loss in the mean -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Slicing
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open Chowla.StepDrop Chowla.Subdirect BCHCoordinates.Frame LastBlock PowerPhase
open scoped TensorProduct BigOperators
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d} {w : Fin d → ℕ} {H p : ℝ}

namespace Axis
def selectCost (s : ℕ) := osc s + 8

theorem select_ge (s : ℕ) : 9 ≤ selectCost s := by
  unfold selectCost
  linarith [osc_one s]

theorem two_exp (hp : 1 ≤ p) : 2 ≤ exp p := by linarith [add_one_le_exp p]

theorem big_window (_hp : 1 ≤ p) (hH : exp (selectCost s*p) ≤ H) :
    1 ≤ exp (-(selectCost s*p))*H := by
  rw [exp_neg,le_inv_mul_iff₀ (exp_pos _),mul_one]
  exact hH

theorem short_length {m n : ℕ} (hp : 1 ≤ p)
    (hH : exp (selectCost s*p) ≤ H) (hm : (m:ℝ) ≤ exp (2*p))
    (hn : (n:ℝ) ≤ 2*⌈exp (-(selectCost s*p))*H⌉₊) :
    (m:ℝ)*n ≤ exp (-(osc s+4)*p)*H := by
  have hH' := (exp_pos _).trans_le hH
  have ht := big_window hp hH
  have hle : (⌈exp (-(selectCost s*p))*H⌉₊:ℝ) ≤ 2*(exp (-(selectCost s*p))*H) := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ exp (-(selectCost s*p))*H)]
  calc
    _ ≤ exp (2*p) * (exp p * (exp p * (exp (-(selectCost s*p))*H))) := by
      have hh := two_exp hp
      apply mul_le_mul hm _ (by positivity) (exp_pos _).le
      apply hn.trans
      apply mul_le_mul hh _ (by positivity) (exp_pos _).le
      exact hle.trans (mul_le_mul_of_nonneg_right hh (by positivity))
    _ = _ := by
      rw [←mul_assoc (exp p) (exp (-(selectCost s*p))),←exp_add,←mul_assoc (exp p),
        ←exp_add,←mul_assoc,←exp_add]
      unfold selectCost
      congr 2
      ring

theorem select_progression {m N : ℕ} {f : ℕ → ℂ} (hp : 1 ≤ p)
    (hH : exp (selectCost s*p) ≤ H) (hN : exp (-p)*H ≤ N)
    (hm : 0 < m) (hm' : (m:ℝ) ≤ exp (2*p)) (hf : exp (-p) ≤ ‖𝔼 i ∈ range N, f i‖) :
    ∃ a n : ℕ, exp (-(selectCost s*p))*H ≤ n ∧ a+m*(n-1) < N ∧
      (m:ℝ)*n ≤ exp (-(osc s+4)*p)*H ∧
      exp (-p) ≤ ‖𝔼 j ∈ range n, f (a+m*j)‖ := by
  let J := ⌈exp (-(selectCost s*p))*H⌉₊
  have hH' := (exp_pos _).trans_le hH
  have hj : exp (-(selectCost s*p))*H ≤ (J:ℝ) := Nat.le_ceil _
  have hJ : 0 < J := Nat.cast_pos (α:=ℝ) |>.mp ((by positivity : 0 < exp (-(selectCost s*p))*H).trans_le hj)
  have hfit : m*J ≤ N := by
    have he : exp (-(osc s+4)*p) ≤ exp (-p) := by
      rw [exp_le_exp]
      nlinarith [osc_one s]
    have hv := short_length hp hH hm' (show (J:ℝ) ≤ 2*J by linarith [Nat.cast_nonneg (α:=ℝ) J])
    have hh := hv.trans ((mul_le_mul_of_nonneg_right he hH'.le).trans hN)
    exact_mod_cast hh
  obtain ⟨a,n,hn,hn',ha,hf⟩ := Chowla.Freeze.progression hm hJ hfit hf
  exact ⟨a,n,hj.trans (Nat.cast_le.mpr hn),ha,
    short_length hp hH hm' (by exact_mod_cast hn'.le),hf⟩

theorem ret_bound (hp : 1 ≤ p) : exp (-(2*p)) ≤ exp (-p) - exp (-(3*p)) := by
  have hn := exp_le_exp.mpr (show -(3*p) ≤ -(2*p) by linarith)
  have he : 2*exp (-(2*p)) ≤ exp (-p) := by
    apply le_trans (mul_le_mul_of_nonneg_right (two_exp hp) (exp_pos _).le)
    rw [←exp_add,show p + -(2*p) = -p by ring]
  linarith

end Axis
end Slicing

end
end AffineElliott
end
