module

public import AffineElliott.PowerPeak
public import Chowla.Vertical.Torus
public import Chowla.Vertical.Abelian

/-! # Explicit linear costs for the central Fourier expansion -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla
open Chowla.Terminal
open Chowla.Direct (Geometry)
open Chowla.MarkedGraph (Supported UnitTest)
open Chowla.Levels (Word)
open Chowla.Vertical
open OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
open OAI.Erdos3
open scoped TensorProduct
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff
variable {s d m r : ℕ} {G : Geometry s d} {D : Scene} {p q : ℝ}

section
open Module NilpotentLieBCHGroup Chowla.Vertical.Central

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (v : L)
theorem direction_norm {p : ℝ} (hd : d ≤ m) (hD : D.GeometryComplexityLE p)
    (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ p) :
    coordinateL2Norm ((D.basis.baseChange ℝ).equivFun (direction D v)) ≤ exp (((m:ℝ)+3)*p) := by
  have hp := (Nat.cast_nonneg _).trans hD.1
  have ha (q : ℚ) (hq : rationalLogHeight q ≤ p) : |(q:ℝ)| ≤ exp p := by
    have hden : 1 ≤ (q.den:ℝ) := by exact_mod_cast q.den_pos
    have hnum : |(q.num:ℝ)| ≤ exp p := by
      simpa using ((rationalLogHeight_le_iff _ _).mp hq).1
    rw [Rat.cast_def, abs_div, abs_of_nonneg (Nat.cast_nonneg q.den : (0:ℝ) ≤ q.den)]
    exact (div_le_self (abs_nonneg _) hden).trans hnum
  refine (coordinateL2Norm_le_card_bound _
    (mul_nonneg (Nat.cast_nonneg (period D v)) (exp_nonneg p)) ?_).trans ?_
  · intro i
    change |(D.basis.baseChange ℝ).repr (direction D v) i| ≤ _
    rw [direction_eq, map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _), rationalLieInclusion_coordinates]
    exact mul_le_mul_of_nonneg_left (ha _ (hv i)) (Nat.cast_nonneg _)
  · rw [Fintype.card_fin]
    have h₁ : (d:ℝ) + 1 ≤ exp p := (add_le_add hD.1 le_rfl).trans (Real.add_one_le_exp _)
    refine (mul_le_mul h₁ (mul_le_mul_of_nonneg_right (period_bound D v hD hv)
      (exp_nonneg _)) (by positivity) (exp_nonneg _)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hp]

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (hz : ∀ w : L, ⁅v,w⁆ = 0)

theorem central_bound {p : ℝ} (hd : d ≤ m) (hD : D.GeometryComplexityLE p)
    (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ p) (t : Vertical.Angle) (x : D.Space) :
    let := D.metricSpace
    dist ((action D v hz).act t x) x ≤ exp (((m:ℝ)+3)*p) * ‖t‖ := by
  let := D.metricSpace
  exact (centralBCHCircleAction_displacement (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 (direction D v)
    (direction_central D v hz) (direction_lattice D v) t x).trans
    (mul_le_mul_of_nonneg_right (direction_norm D v hd hD hv) (norm_nonneg _))

end

def capDegree (m : ℕ) := (m+5)*3+5*3+1

def modeDegree (m : ℕ) := capDegree m * (2*m)

theorem height_power_bound {T O : ℝ} (hT : 4 ≤ T) (_hd : d ≤ m) (hd' : (d:ℝ)+1 ≤ T)
    (h₀ : 0 ≤ O) (ho : O ≤ T^(m+4)) :
    Vertical.height d O (1/(2*T^3)/2) ≤ T^(capDegree m) := by
  have h : 1 ≤ T := by linarith
  have ht : 0 < T := by linarith
  have h₁ : O+1 ≤ T^(m+5) := by
    rw [show m+5 = m+4+1 by omega,pow_succ]
    nlinarith [one_le_pow₀ h (n:=m+4)]
  have h₂ : (1/(2*T^3)/2/((d:ℝ)+1))⁻¹ ≤ T^5 := by
    have hu := hd'
    have hv := mul_le_mul hT hu (by positivity) ht.le
    field_simp
    nlinarith
  have h₃ :
      (O+1)^3 / (1/(2*T^3)/2/((d:ℝ)+1))^3 ≤ T^((m+5)*3+5*3) := by
    rw [div_eq_mul_inv,← inv_pow,pow_add,pow_mul,pow_mul]
    gcongr
  unfold Vertical.height Vertical.cap capDegree
  rw [pow_succ T ((m+5)*3+5*3)]
  nlinarith [one_le_pow₀ h (n:=(m+5)*3+5*3)]

theorem card_mode_bound {T O : ℝ} (hT : 4 ≤ T) (hd : d ≤ m) (hd' : (d:ℝ)+1 ≤ T)
    (h₀ : 0 ≤ O) (ho : O ≤ T^(m+4)) :
    (Vertical.height d O (1/(2*T^3)/2))^(2*d) ≤ T^(modeDegree m) := by
  have h : 1 ≤ T := by linarith
  have h₁ := (Vertical.height_pos d h₀ (by positivity : 0 < 1/(2*T^3)/2)).le
  rw [modeDegree,pow_mul T]
  exact (pow_le_pow_left₀ h₁ (height_power_bound hT hd hd' h₀ ho) _).trans
    (pow_le_pow_right₀ (one_le_pow₀ h) (by omega))

end LastBlock

end
end AffineElliott
end
