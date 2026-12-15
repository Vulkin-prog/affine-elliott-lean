module

public import AffineElliott.HorizontalGrid

/-! # Uniform self-comparisons on a fixed rational Lie algebra -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla Chowla.Direct Chowla.Terminal Chowla.StepDrop Chowla.Pair
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open scoped TensorProduct BigOperators NNReal
namespace FH

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d : ℕ} {G : Geometry s d} {T : Nil G}

theorem finite_height {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (e : Module.Basis (Fin d) ℚ L) (R : ℝ) :
    {v : L | ∀ j, rationalLogHeight (e.repr v j) ≤ R}.Finite := by
  let U := {v : L | ∀ j, rationalLogHeight (e.repr v j) ≤ R}
  let f : U → (Fin d → ↥(boundedRationalCandidates ⌊exp R⌋₊)) :=
    fun v j => ⟨e.repr v.val j,
      mem_boundedRationalCandidates ((Subdirect.height_floor_exp _ _).mpr (v.property j))⟩
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply e.repr.injective
    exact Finsupp.ext fun j => congrArg Subtype.val (congrFun h j)
  have : Finite U := Finite.of_injective f hi
  exact Set.toFinite U

theorem finite_small {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (D : RationalFilteredNilmanifold L s d) (R : ℝ) :
    {K : LieSubalgebra ℚ L | Small D K R}.Finite := by
  let U := {K : LieSubalgebra ℚ L | Small D K R}
  let S := {v : L | ∀ j, rationalLogHeight (D.basis.repr v j) ≤ R}
  have : Finite S := (finite_height D.basis R).to_subtype
  have h (K : U) : ∃ v : Fin d → S,
      Submodule.span ℚ (Set.range (fun i => (v i).val)) = K.val.toSubmodule := by
    obtain ⟨v,hv,hh⟩ := K.property
    exact ⟨fun i => ⟨v i,hh i⟩,hv⟩
  choose f hf using h
  have hi : Function.Injective f := by
    intro x y hxy
    have he : x.val.toSubmodule = y.val.toSubmodule := by rw [← hf,← hf,hxy]
    apply Subtype.ext
    ext z
    change z ∈ x.val.toSubmodule ↔ z ∈ y.val.toSubmodule
    rw [he]
  have : Finite U := Finite.of_injective f hi
  exact Set.toFinite U

def Admissible (G : Geometry s d) : Prop :=
  ∃ w : Fin d → ℕ, ∀ j, G.model.filtration.layer j =
    Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})

/-- No large test survives a fixed nonzero horizontal approximation. -/
def NoApprox (D : ℕ → Scene) (G : Geometry s d) (r : ℝ) : Prop :=
  ∀ (χ : G.L →ₗ[ℚ] ℚ), χ ≠ 0 → Subdirect.Horizontal χ → ∀ C : ℝ,
    ∀ᶠ i in atTop, ∀ (f : Levels.Word) (T : Nil G),
    Native G (D i).h r 1 f T → (D i).Large (exp r) 1 f →
    ¬ Chowla.Horizontal.Approx χ T s 1 (D i).h C

theorem NoApprox.no_edge {D : ℕ → Scene} {r : ℝ} (hs : 1 ≤ s) (h : NoApprox D G r)
    (hh : ∀ i, 0 < (D i).h) {p q : ℕ} (hpq : p ≠ q) (hq : 0 < q) (R : ℝ) :
    ∀ᶠ i in atTop, ∀ (f : Levels.Word) (T : Nil G),
      Native G (D i).h r 1 f T → (D i).Large (exp r) 1 f → CenterMode G T →
      ¬ Factored G (D i).h 1 1 p q T T (((s:ℝ)+1) * (D i).h) R := by
  let U := {K : LieSubalgebra ℚ (Bool → G.L) | Small (square G) K R ∧
    Submodule.span ℚ (paired K p q 0) ≠ ⊤}
  have hu : U.Finite := (finite_small (square G) R).subset (fun _ h => h.1)
  have h' : ∀ᶠ i in atTop, ∀ K ∈ U, ∀ (f : Levels.Word) (T : Nil G),
      Native G (D i).h r 1 f T → (D i).Large (exp r) 1 f →
      ∀ z : Edge G K p q R, z.test = T → z.h ≠ (D i).h := by
    refine (eventually_all_finite hu).mpr fun K hK => ?_
    obtain ⟨χ,C,hχ,hc,_,ha⟩ := horizontal_grid (G:=G) hs R hK.2
    filter_upwards [h χ hχ hc C] with i he f T hf hl z hz hzi
    exact he f T hf hl (by rw [← hz,← hzi];exact ha z)
  filter_upwards [h'] with i hi f T hf hl ht
  rintro ⟨b,_,hub,_,_,K,A,view,hK,hA,hS,h₁,h₂,hview,hobs,_⟩
  have hk : K ∈ U := ⟨hK,incompatible hpq ht view hview A.observable hobs hA⟩
  have hb : b ≤ (D i).h := by have := Nat.le_mul_of_pos_left b hq;omega
  obtain ⟨E,B,V,m,he,hE,hm,hmb,hV,hB⟩ := hS
  let z : Edge G K p q R :=
    ⟨_,b,m,T,E,B,V,hh i,hb,hE,hm,hmb,hV,hB,by rw [he];exact h₁,by rw [he];exact h₂⟩
  exact hi K hk f T hf hl z rfl rfl

end FH

end
end AffineElliott
end
