module

public import AffineElliott.JetRules

/-! # The differential equation for a scaled displacement -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace BCHCoordinates
open OAI.Erdos3 Module LieModule
open scoped TensorProduct
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

/-- Conjugation by a first-order displacement has no higher terms on an
infinitesimal input. The two infinitesimals below are independent. -/
theorem double_step (hs : 2 ≤ s) (hn : lowerCentralSeries ℚ L L s = ⊥)
    (x y u : L) :
    lieBCH s
      (lieBCH s (jet 0 (jet (-x) 0)) (jet (jet 0 u) 0))
      (jet 0 (jet x y)) = jet (jet 0 u) (jet 0 (y - ⁅x,u⁆)) := by
  let a := jet 0 (jet (-x) 0)
  let b := jet (jet 0 u) 0
  let c := jet 0 (jet x y)
  have h := dualLie_lowerCentralSeries_eq_bot (dualLie_lowerCentralSeries_eq_bot hn)
  have hj (z : DualLieAlgebra L) : ⁅(0:DualLieAlgebra L),z⁆ = 0 := zero_lie (L:=DualLieAlgebra L) z
  have hac : ⁅a,c⁆ = 0 := by
    simp only [a,c,jet_lie,lie_zero,hj,add_zero,jet_zero]
  have hab : ⁅a,b⁆ = jet 0 (jet 0 (-⁅x,u⁆)) := by
    simp only [a,b,jet_lie,lie_zero,hj,zero_add,add_zero,neg_lie]
  have h₁ : ⁅a,⁅a,b⁆⁆ = 0 := by
    rw [hab]; simp only [a,jet_lie,lie_zero,hj,add_zero,jet_zero]
  have h₂ : ⁅b,⁅a,b⁆⁆ = 0 := by
    rw [hab]; simp only [b,jet_lie,lie_zero,hj,zero_lie,add_zero,jet_zero]
  have hb : b + ⁅a,b⁆ = jet (jet 0 u) (jet 0 (-⁅x,u⁆)) := by
    rw [hab]; simp only [b,jet_add,add_zero,zero_add]
  have hc : a+c = jet 0 (jet 0 y) := by
    simp only [a,c,jet_add,add_zero,zero_add,neg_add_cancel]
  have hz : ⁅b + ⁅a,b⁆,a + c⁆ = 0 := by
    rw [hb,hc]; simp only [jet_lie,lie_zero,zero_lie,add_zero,jet_zero]
  change lieBCH s (lieBCH s a b) c = _
  calc
    _ = lieBCH s (lieBCH s (lieBCH s a b) (-a)) (lieBCH s a c) := by
      rw [lieBCH_assoc h (lieBCH s a b) (-a),←lieBCH_assoc h (-a),lieBCH_neg_left h,lieBCH_zero_left h]
    _ = _ := by
      rw [lieBCH_conjugation_of_central_commutator hs a b h₁ h₂,
        lieBCH_eq_add_of_lie_eq_zero h hac,lieBCH_eq_add_of_lie_eq_zero h hz,hb,hc]
      rw [jet_add,add_zero,jet_add,add_zero,add_comm (-⁅x,u⁆),sub_eq_add_neg]

def variation (s : ℕ) (x y : L) : L :=
  dualTangentLinear (lieBCH s (jet (-x) 0) (jet x y))

theorem variation_eq (hn : lowerCentralSeries ℚ L L s = ⊥) (x y : L) :
    lieBCH s (jet (-x) 0) (jet x y) = jet 0 (variation s x y) := by
  have h := jet_parts (lieBCH s (jet (-x) 0) (jet x y))
  rw [base_bch,base_jet,base_jet,lieBCH_neg_left hn] at h
  exact h.symm

variable [LieAlgebra ℝ L]

def speed (s : ℕ) (x y : L) (t : ℝ) := variation s (t • x) (t • y)

theorem speed_zero (hn : lowerCentralSeries ℚ L L s = ⊥) (x y : L) :
    speed s x y 0 = 0 := by
  simp only [speed,variation,zero_smul,neg_zero,jet_zero,
    lieBCH_zero_left (dualLie_lowerCentralSeries_eq_bot hn),map_zero]

theorem jet_line (hn : lowerCentralSeries ℚ L L s = ⊥) (x y : L) (a b : ℝ) :
    lieBCH s (jet (a • x) (a • y)) (jet (b • x) (b • y)) =
      jet ((a+b) • x) ((a+b) • y) := by
  rw [lieBCH_eq_add_of_lie_eq_zero (dualLie_lowerCentralSeries_eq_bot hn) ?_]
  · rw [jet_add,add_smul,add_smul]
  · rw [jet_lie]
    simp only [smul_lie,lie_smul,lie_self,smul_zero,←smul_add,
      show ⁅y,x⁆ + ⁅x,y⁆ = 0 by rw [←lie_skew y x,neg_add_cancel],jet_zero]

theorem speed_shift (hn : lowerCentralSeries ℚ L L s = ⊥) (x y : L) (t a : ℝ) :
    lieBCH s (lieBCH s (jet (a • (-x)) (a • (0:L))) (jet 0 (speed s x y t)))
      (jet (a • x) (a • y)) = jet 0 (speed s x y (t+a)) := by
  have h (b : ℝ) : lieBCH s (jet (b • (-x)) (b • (0:L))) (jet (b • x) (b • y)) =
      jet 0 (speed s x y b) := by
    rw [smul_zero,smul_neg]
    exact variation_eq hn _ _
  have hd := dualLie_lowerCentralSeries_eq_bot hn
  rw [←h t,←lieBCH_assoc hd,jet_line hn,lieBCH_assoc hd,jet_line hn,add_comm a t,h]

theorem Rules.jet_tracked (R : Rules L) (x y : L) (hline : ∀ w : L, R.atZero (fun t => t • w) w) :
    R.dual.tracks (fun a => jet (a • x) (a • y)) (jet 0 (jet x y)) := by
  unfold Rules.tracks
  simp only [base_jet,tangent_jet,zero_smul,jet_zero]
  exact ⟨trivial,by
    change R.atZero (fun a => dualBaseLinear (jet (a • x) (a • y))) (dualBaseLinear (jet x y)) ∧
      R.atZero (fun a => dualTangentLinear (jet (a • x) (a • y))) (dualTangentLinear (jet x y))
    simp only [base_jet,tangent_jet]; exact ⟨hline _,hline _⟩⟩

theorem Rules.speed_deriv (R : Rules L) (hs : 2 ≤ s) (hn : lowerCentralSeries ℚ L L s = ⊥)
    (hline : ∀ w : L, R.atZero (fun t => t • w) w) (x y : L) (t : ℝ) :
    R.atZero (fun a => speed s x y (t+a)) (y - ⁅x,speed s x y t⁆) := by
  let z := jet 0 (speed s x y t)
  have hz : R.dual.tracks (fun _ => z) (jet z 0) := by
    simp only [Rules.tracks,base_jet,tangent_jet]
    exact ⟨trivial,R.dual.const z⟩
  have h := R.dual.closed.bch s (R.dual.closed.bch s
    (R.jet_tracked (-x) 0 hline) hz) (R.jet_tracked x y hline)
  dsimp only [z] at h
  simp only [speed_shift hn, double_step hs hn,Rules.tracks,tangent_jet] at h
  have hh := h.2.2
  simp only [tangent_jet] at hh
  exact hh

end BCHCoordinates

end
end AffineElliott
end
