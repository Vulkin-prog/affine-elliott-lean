module

public import OAI.Combinatorics.Progressions.Nilpotent.FilteredAdjointFirstBracket

/-! # First order calculus for rational Lie polynomials -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace BCHCoordinates
open OAI.Erdos3 Module LieModule
open scoped TensorProduct
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

/-- Evaluation in the algebra of dual numbers records the value and velocity. -/
def jet (x y : L) : DualLieAlgebra L := dualConstantLie x + dualInfinitesimal y

@[simp] theorem base_jet (x y : L) : dualBaseLinear (jet x y) = x := by simp [jet]
@[simp] theorem tangent_jet (x y : L) : dualTangentLinear (jet x y) = y := by simp [jet]
@[simp] theorem jet_zero : jet (0:L) 0 = 0 := by simp [jet]
@[simp] theorem jet_parts (z : DualLieAlgebra L) :
    jet (dualBaseLinear z) (dualTangentLinear z) = z := (dualLie_decomposition z).symm

theorem jet_add (x y u v : L) : jet x y + jet u v = jet (x+u) (y+v) := by
  simp only [jet,map_add]; abel

theorem jet_neg (x y : L) : -jet x y = jet (-x) (-y) := by
  simp only [jet,map_neg]; abel

theorem jet_sub (x y u v : L) : jet x y - jet u v = jet (x-u) (y-v) := by
  simp only [sub_eq_add_neg,jet_neg,jet_add]

theorem jet_smul (a : ℚ) (x y : L) : a • jet x y = jet (a • x) (a • y) := by
  simp [jet,smul_add]

theorem jet_lie (x y u v : L) : ⁅jet x y,jet u v⁆ = jet ⁅x,u⁆ (⁅y,u⁆ + ⁅x,v⁆) := by
  have h₁ : ⁅dualInfinitesimal y,dualConstantLie u⁆ = dualInfinitesimal ⁅y,u⁆ := by
    change ⁅DualNumber.eps ⊗ₜ[ℚ] y, (1:DualNumber ℚ) ⊗ₜ[ℚ] u⁆ = _
    rw [LieAlgebra.ExtendScalars.bracket_tmul,mul_one]; rfl
  have h₂ : ⁅dualConstantLie x,dualInfinitesimal v⁆ = dualInfinitesimal ⁅x,v⁆ := by
    change ⁅(1:DualNumber ℚ) ⊗ₜ[ℚ] x, DualNumber.eps ⊗ₜ[ℚ] v⁆ = _
    rw [LieAlgebra.ExtendScalars.bracket_tmul,one_mul]; rfl
  unfold jet
  rw [LieRing.lie_add (dualConstantLie x + dualInfinitesimal y) (dualConstantLie u)
      (dualInfinitesimal v),
    LieRing.add_lie (dualConstantLie x) (dualInfinitesimal y) (dualConstantLie u),
    LieRing.add_lie (dualConstantLie x) (dualInfinitesimal y) (dualInfinitesimal v),
    h₁,h₂,dualInfinitesimal_lie,map_add,LieHom.map_lie]; abel

theorem tangent_lie (x y : DualLieAlgebra L) :
    dualTangentLinear ⁅x,y⁆ =
      ⁅dualTangentLinear x,dualBaseLinear y⁆ + ⁅dualBaseLinear x,dualTangentLinear y⁆ := by
  simpa only [jet_parts,tangent_jet] using congrArg dualTangentLinear
    (jet_lie (dualBaseLinear x) (dualTangentLinear x) (dualBaseLinear y) (dualTangentLinear y))

theorem base_bch (s : ℕ) (x y : DualLieAlgebra L) :
    dualBaseLinear (lieBCH s x y) = lieBCH s (dualBaseLinear x) (dualBaseLinear y) :=
  map_lieBCH dualBaseLie _ _ _

/-- Derivative rules needed below. The derivative is taken at zero
and the parameter has been translated to that point. -/
structure Rules (L : Type*) [LieRing L] [LieAlgebra ℚ L] where
  atZero : (ℝ → L) → L → Prop
  const : ∀ x, atZero (fun _ => x) 0
  add : ∀ {f g x y}, atZero f x → atZero g y → atZero (fun t => f t + g t) (x+y)
  scale : ∀ a : ℚ, ∀ {f x}, atZero f x → atZero (fun t => a • f t) (a • x)
  bracket : ∀ {f g x y}, atZero f x → atZero g y →
    atZero (fun t => ⁅f t,g t⁆) (⁅x,g 0⁆ + ⁅f 0,y⁆)

def Rules.dual (R : Rules L) : Rules (DualLieAlgebra L) where
  atZero f z := R.atZero (fun t => dualBaseLinear (f t)) (dualBaseLinear z) ∧
    R.atZero (fun t => dualTangentLinear (f t)) (dualTangentLinear z)
  const z := by simp only [map_zero]; exact ⟨R.const _,R.const _⟩
  add hf hg := by
    simp only [map_add]; exact ⟨R.add hf.1 hg.1,R.add hf.2 hg.2⟩
  scale a := by
    intro f x hf
    simp only [map_smul]; exact ⟨R.scale a hf.1,R.scale a hf.2⟩
  bracket hf hg := by
    simp only [dualBaseLinear_lie,tangent_lie,map_add]
    refine ⟨R.bracket hf.1 hg.1,?_⟩
    rw [add_add_add_comm]
    exact R.add (R.bracket hf.2 hg.1) (R.bracket hf.1 hg.2)

end BCHCoordinates

end
end AffineElliott
end
