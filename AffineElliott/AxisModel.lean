module

public import AffineElliott.AxisKernel
public import AffineElliott.KernelComponent
public import AffineElliott.FixedSubalgebra

/-! # Simultaneous model for every residue of the projected path -/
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

open VectorPolynomial
variable {g : D.filtration.realification.PolynomialOrbit wt}
namespace Axis
variable (A : Axis D w g H p)

structure Model (A : Axis D w g H p) where
  E : RationalFilteredNilmanifold A.K s (finrank ℚ A.K)
  eq : E.filtration = A.F
  common : KernelModel D p A.hor E
  weights : Fin (finrank ℚ A.K) → ℕ
  layers : ∀ k, E.filtration.layer k = Submodule.span ℚ (E.basis '' {j | k ≤ weights j})

theorem unit_height (i : Fin d) :
    RationalHeightLE (D.basis.repr A.U i) ⌈exp p⌉₊ := by
  have hq : RationalHeightLE (A.χ (D.basis A.i))⁻¹ ⌈exp p⌉₊ := by
    have h := rationalHeightLE_ceil_exp (A.height A.i)
    have he := Rat.den_inv_of_ne_zero (inv_ne_zero A.nz)
    rw [inv_inv] at he
    exact ⟨he ▸ h.2,(Rat.den_inv_of_ne_zero A.nz).trans_le h.1⟩
  by_cases h : A.i = i
  · simpa [U,h] using hq
  · simpa [U,Finsupp.single_apply,Ne.symm h] using rationalHeightLE_zero (one_le_ceil_exp p)

theorem model (hD : D.GeometryComplexityLE p) (hp : 1 ≤ p) : Nonempty A.Model := by
  have hp' := zero_le_one.trans hp
  obtain ⟨E,hf,hl,hE,he,hsel⟩ := fixed_subalgebra_selected D A.K _
    (Chowla.Horizontal.project_span D.basis A.hor A.U A.unit_form)
    (p:=4*(p+1)) (by linarith) (hD.mono D (by linarith))
    (Chowla.Horizontal.project_height D.basis hp' A.height A.unit_height)
  have hgl : (subDegree d:ℝ)*(4*(p+1)) ≤ kernelLoss d*p := by
    unfold kernelLoss
    linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (subDegree d)) hp]
  have hne : A.χ ≠ 0 := fun h => A.nz (by rw [h,LinearMap.zero_apply])
  have hd := Chowla.Horizontal.kernel_lt D A.hor hne
  obtain ⟨weights,hw⟩ := A.induced_layers E.basis hsel
  exact ⟨⟨E,hf,⟨hd,hl.le,hE.mono E hgl,he⟩,weights,fun k => by rw [hf]; exact hw k⟩⟩

namespace Model
variable {A} (M : A.Model)

theorem incl : Filtered M.E.filtration D.filtration A.K.incl.toLinearMap := by
  rw [M.eq]
  exact A.incl_filtered

theorem project : Filtered D.filtration M.E.filtration A.P := by
  rw [M.eq]
  exact A.P_filtered

def inner (c : ℤ) := transport D.filtration M.E.filtration A.P M.project (A.middle c)

theorem push_inner (hs : 1 ≤ s) (c : ℤ) :
    push M.E.filtration D.filtration A.K.incl M.incl (M.inner c) = A.middle c := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  rw [push_coeff,inner,transport_coeff]
  change realificationLieHom (Chowla.Horizontal.kernel A.hor).incl
    ((Chowla.Horizontal.project A.hor A.U A.unit_form).baseChange ℝ
      (coefficients (A.middle c).coord.val α)) = _
  rw [Chowla.Horizontal.project_real,A.horizontal_zero hs,zero_smul,sub_zero]

end Model
end Axis
end Slicing

end
end AffineElliott
end
