module

public import AffineElliott.DualJets

/-! # First variations commute with arbitrary BCH polynomials -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace BCHCoordinates
open OAI.Erdos3 Module LieModule
open scoped TensorProduct
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

variable {M : Type*} [LieRing M] [LieAlgebra ℚ M]

structure ClosedUnderLie (R : (ℝ → L) → M → Prop) : Prop where
  zero : R (fun _ => 0) 0
  add : ∀ {f g x y}, R f x → R g y → R (fun t => f t + g t) (x+y)
  scale : ∀ a : ℚ, ∀ {f x}, R f x → R (fun t => a • f t) (a • x)
  bracket : ∀ {f g x y}, R f x → R g y → R (fun t => ⁅f t,g t⁆) ⁅x,y⁆

variable {A : (ℝ → L) → M → Prop}

theorem ClosedUnderLie.sum (h : ClosedUnderLie A)
    {ι : Type*} (I : Finset ι) {v : ι → ℝ → L} {w : ι → M}
    (hv : ∀ i, A (v i) (w i)) :
    A (fun t => ∑ i ∈ I, v i t) (∑ i ∈ I, w i) := by
  induction I using Finset.induction_on with
  | empty => simpa using h.zero
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    exact h.add (hv i) ih

theorem ClosedUnderLie.word (h : ClosedUnderLie A)
    {X : Type*} (f : ℝ → X → L) (g : X → M) (hfg : ∀ i, A (fun t => f t i) (g i))
    (w : FreeSemigroup X) :
    A (fun t => dynkinWord (f t) w) (dynkinWord g w) := by
  have hl (l : List X) {a : ℝ → L} {b : M} (hA : A a b) :
      A (fun t => rightBracketList (f t) l (a t)) (rightBracketList g l b) := by
    induction l generalizing a b with
    | nil => exact hA
    | cons i l ih => exact ih (h.bracket hA (hfg i))
  exact hl w.tail (hfg w.head)

theorem ClosedUnderLie.bch (h : ClosedUnderLie A) (s : ℕ)
    {f g : ℝ → L} {x y : M} (hf : A f x) (hg : A g y) :
    A (fun t => lieBCH s (f t) (g t)) (lieBCH s x y) := by
  simp only [lieBCH_bracket_formula]
  exact h.sum _ fun w => h.scale _ (h.word (fun t => ![f t,g t]) ![x,y]
    (fun i => by fin_cases i; exact hf; exact hg) w)

variable {f g : ℝ → L} {x y : L}

def Rules.tracks (R : Rules L) (f : ℝ → L) (z : DualLieAlgebra L) : Prop :=
  dualBaseLinear z = f 0 ∧ R.atZero f (dualTangentLinear z)

theorem Rules.closed (R : Rules L) : ClosedUnderLie R.tracks where
  zero := by simp only [tracks,map_zero]; exact ⟨trivial,R.const _⟩
  add hf hg := by
    simp only [tracks,map_add,hf.1,hg.1]; exact ⟨trivial,R.add hf.2 hg.2⟩
  scale a := by
    intro f z hf
    simp only [tracks,map_smul,hf.1]; exact ⟨trivial,R.scale a hf.2⟩
  bracket hf hg := by
    simp only [tracks,dualBaseLinear_lie,tangent_lie,hf.1,hg.1]
    exact ⟨trivial,R.bracket hf.2 hg.2⟩

theorem Rules.bch (R : Rules L) (s : ℕ) (hf : R.atZero f x) (hg : R.atZero g y) :
    R.atZero (fun t => lieBCH s (f t) (g t))
      (dualTangentLinear (lieBCH s (jet (f 0) x) (jet (g 0) y))) :=
  (R.closed.bch s (show R.tracks f (jet (f 0) x) by simpa [tracks] using hf)
    (show R.tracks g (jet (g 0) y) by simpa [tracks] using hg)).2

end BCHCoordinates

end
end AffineElliott
end
