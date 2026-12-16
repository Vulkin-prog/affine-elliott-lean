module

public import AffineElliott.HorizontalStep
public import AffineElliott.CentralGraph

/-! # From a horizontal character on many vertices to a dimension drop -/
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

open Chowla.Levels (Word)
open Chowla.MarkedGraph (Blocks Graph width)
variable {ι : Type*} {z : ι → ℕ} {f : ι → Word} {T : ι → Nil G} {A : ℕ}

/-- A common rational horizontal form with a separate approximation
on each vertex in a large set. The height parameter is logarithmic. -/
def Obstruction (D : Scene) (G : Geometry s d) (z : ι → ℕ) (T : ι → Nil G)
    (A : ℕ) (p : ℝ) : Prop :=
  ∃ χ : G.L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ Subdirect.Horizontal χ ∧
    (∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ p) ∧
    ∃ W : Finset ι, D.Y ≤ exp p * W.card ∧
      ∀ i ∈ W, Horizontal.Approx χ (T i) A (z i) D.h (exp p)

theorem Obstruction.mono (h : Obstruction D G z T A p) (hpq : p ≤ q) :
    Obstruction D G z T A q := by
  obtain ⟨χ,hn,hhor,hχ,W,hW,ha⟩ := h
  have he := exp_le_exp.mpr hpq
  exact ⟨χ,hn,hhor,fun i => (hχ i).trans hpq,W,
    hW.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)),fun i hi => (ha i hi).mono he⟩

theorem Obstruction.drop (h : Obstruction D G z T A p)
    (hb : Blocks D.X D.h z) (hz : Function.Injective z)
    (hl : ∀ i, D.Large (exp p) (z i) (f i))
    (ht : ∀ i, Native G D.h p (z i) (f i) (T i)) (hy : 0 < D.Y)
    (hp : 1 ≤ p) (hq : horizontalLoss s d A*p ≤ q) :
    ∃ e < d, CommonPeak D (Horizontal.step s A) e q := by
  obtain ⟨χ,hχ,hhor,hχ',W,hW,happ⟩ := h
  have hh : Blocks D.X D.h (fun w : W.image z => w.val) := by
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hb.extent i
    · rintro ⟨x,hx⟩ ⟨y,hy⟩ hne
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact hb.sep i j (fun he => hne (Subtype.ext (congrArg z he)))
  have hm : D.Many (exp p) (fun u g => ∃ t : Nil G, Native G D.h p u g t ∧
      Horizontal.Approx χ t A u D.h (exp p)) := by
    refine ⟨Real.one_le_exp (zero_le_one.trans hp),W.image z,hh,?_,?_⟩
    · rw [card_image_of_injective _ hz]
      exact hW
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact ⟨f i,⟨T i,ht i,happ i hi⟩,hl i⟩
  obtain ⟨e,he,E,hE⟩ := horizontal_step G χ hhor hχ hχ' hy hp hq hm
  exact ⟨e,he,e,le_rfl,E,hE⟩

end LastBlock

end
end AffineElliott
end
