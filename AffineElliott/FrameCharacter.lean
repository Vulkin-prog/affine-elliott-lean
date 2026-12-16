module

public import AffineElliott.FramePath
public import Chowla.Subdirect.Samples

/-! # Pull a nonzero horizontal character through the frame -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace BCHCoordinates
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module QuotientGroup
open scoped TensorProduct
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d} {w : Fin d → ℕ}

namespace Frame
variable (A : Frame D w)

open Chowla.Subdirect

def form (k : Fin d → ℤ) : L →ₗ[ℚ] ℚ := A.b.constr ℚ (fun i => (k i:ℚ))

theorem form_b (k : Fin d → ℤ) (i : Fin d) : A.form k (A.b i) = (k i:ℚ) := by
  rw [form,Basis.constr_basis]

theorem form_basis (k : Fin d → ℤ) (i : Fin d) :
    A.form k (D.basis i) = (k (A.perm i):ℚ) := by
  simpa only [A.b_apply,Equiv.symm_apply_apply] using A.form_b k (A.perm i)

theorem form_ne {k : Fin d → ℤ} (h : k ≠ 0) : A.form k ≠ 0 := by
  intro he
  apply h
  funext i
  have hi := A.form_b k i
  rw [he,LinearMap.zero_apply] at hi
  exact_mod_cast hi.symm

theorem form_real (k : Fin d → ℤ) (x : ℝ ⊗[ℚ] L) :
    realForm (A.form k) x = A.B * ∑ i, (k i:ℝ) * A.E.equivFun x i := by
  rw [realForm_expand A.e,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [A.e_apply,map_smul,A.form_b,smul_eq_mul,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast]
  change A.E.equivFun x i * _ = _
  ring

theorem form_horizontal {k : Fin d → ℤ} (h : IsCoordHorizChar A.c k) :
    Horizontal (A.form k) := by
  have hb (i j : Fin d) : A.form k ⁅A.e i,A.e j⁆ = 0 := by
    have hh := A.form_real k ⁅A.E i,A.E j⁆
    rw [show ∑ r, (k r:ℝ) * A.E.equivFun ⁅A.E i,A.E j⁆ r = 0 from h i j,mul_zero] at hh
    unfold E at hh
    rw [Basis.baseChange_apply,Basis.baseChange_apply,LieAlgebra.ExtendScalars.bracket_tmul,
      realForm_tmul,one_mul,one_mul] at hh
    exact_mod_cast hh
  intro x y
  rw [← A.e.sum_repr x,← A.e.sum_repr y]
  simp only [sum_lie,lie_sum,smul_lie,lie_smul,map_sum,map_smul,hb,smul_zero,sum_const_zero]

theorem form_coords {k : Fin d → ℤ} (h : IsCoordHorizChar A.c k) (x : D.RealGroup) :
    realForm (A.form k) x.coord = A.B * ∑ i, (k i:ℝ) * A.coords x i := by
  have he := sum_mul_expToMalcev_of_isCoordHorizChar (c:=A.c) A.triangular h
    (A.E.equivFun x.coord)
  simp only [Algebra.algebraMap_self,RingHom.id_apply] at he
  rw [A.form_real,coords,he]

end Frame
end BCHCoordinates

end
end AffineElliott
end
