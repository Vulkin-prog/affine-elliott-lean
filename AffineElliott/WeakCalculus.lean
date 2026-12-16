module

public import AffineElliott.DualFlow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # The differential equation in each linear coordinate -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace BCHCoordinates
open OAI.Erdos3 Module LieModule
open scoped TensorProduct
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

variable [LieAlgebra ℝ L] {ι : Type*} [Fintype ι] (e : Basis ι ℝ L)

/-- Componentwise differentiation avoids a choice of norm on the Lie algebra. -/
def Weak (f : ℝ → L) (x : L) : Prop :=
  ∀ φ : L →ₗ[ℝ] ℝ, HasDerivAt (fun t => φ (f t)) (φ x) 0

omit [LieAlgebra ℚ L] in
theorem bracket_components (φ : L →ₗ[ℝ] ℝ) (x y : L) :
    φ ⁅x,y⁆ = ∑ i, e.repr x i * φ ⁅e i,y⁆ := by
  conv_lhs => rw [←e.sum_repr x]
  simp only [sum_lie,map_sum,smul_lie,map_smul,smul_eq_mul]

omit [LieAlgebra ℚ L] in
include e in
theorem weak_bracket {f g : ℝ → L} {x y : L} (hf : Weak f x) (hg : Weak g y) :
    Weak (fun t => ⁅f t,g t⁆) (⁅x,g 0⁆ + ⁅f 0,y⁆) := by
  intro φ
  have hfun : (fun t => φ ⁅f t,g t⁆) = fun t =>
      ∑ i, e.repr (f t) i * φ ⁅e i,g t⁆ := funext fun _ => bracket_components e φ _ _
  rw [hfun,map_add,bracket_components e φ x (g 0),bracket_components e φ (f 0) y,
    ← sum_add_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hi : HasDerivAt (fun t => φ ⁅e i,g t⁆) (φ ⁅e i,y⁆) 0 :=
    hg (φ.comp (LieAlgebra.ad ℝ L (e i)))
  exact (hf (e.coord i)).mul hi

def rules (e : Basis ι ℝ L) : Rules L where
  atZero := Weak
  const a φ := by rw [map_zero]; exact hasDerivAt_const _ _
  add hf hg φ := by
    simp only [map_add]; exact (hf φ).add (hg φ)
  scale a := by
    intro f x hf φ
    simp only [←Rat.cast_smul_eq_qsmul ℝ,map_smul,smul_eq_mul]
    exact (hf φ).const_mul _
  bracket hf hg := weak_bracket e hf hg

omit [LieAlgebra ℚ L] in
theorem weak_line (x : L) : Weak (fun t => t • x) x := by
  intro φ
  simp only [map_smul,smul_eq_mul]
  simpa using (hasDerivAt_id' (0:ℝ)).mul_const (φ x)

theorem translated {f : ℝ → ℝ} {y t : ℝ}
    (h : HasDerivAt (fun a => f (t+a)) y 0) : HasDerivAt f y t := by
  have h' : HasDerivAt (fun a => f (t+a)) y (t-t) := by rwa [sub_self]
  simpa [Function.comp_def] using h'.comp (h:=fun x : ℝ => x-t) t ((hasDerivAt_id' t).sub_const t)

include e in
theorem speed_derivative (hs : 2 ≤ s) (hn : lowerCentralSeries ℚ L L s = ⊥)
    (x y : L) (t : ℝ) (φ : L →ₗ[ℝ] ℝ) :
    HasDerivAt (fun u => φ (speed s x y u)) (φ (y - ⁅x,speed s x y t⁆)) t := by
  have h : Weak (fun a => speed s x y (t+a)) (y - ⁅x,speed s x y t⁆) :=
    (rules e).speed_deriv hs hn weak_line x y t
  exact translated (h φ)

end BCHCoordinates

end
end AffineElliott
end
