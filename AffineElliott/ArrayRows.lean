module

public import AffineElliott.PowerRanges

/-! # All terminal choices on a single array -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla
open Chowla.Terminal
open Chowla.Ladder (R)
open Chowla.Levels (Word)
open Chowla.Direct (Geometry Grid NativeWord)
open ErdosGRH
variable {a b B C : ℝ} {j s d k m u h : ℕ} {p q : ℝ} {D : Scene}
variable {X Z : ℕ → ℝ} {σ : ℕ → Signal} {E β : ℝ}

/-- All admissible choices on one array. The value of the first scale may
vary even when two rows happen to have the same terminal dyad. -/
def rows (X Z : ℕ → ℝ) (σ : ℕ → Signal) (a b B C : ℝ) (j : ℕ) : Filter Scene where
  sets := {U | ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
    (⟨σ i,Z i,P,Q,h,S,j⟩ : Scene) ∈ U}
  univ_sets := Eventually.of_forall fun _ _ _ _ _ _ => trivial
  sets_of_superset := by
    intro U V h h'
    filter_upwards [h] with i hi
    exact fun P Q l S w => h' (hi P Q l S w)
  inter_sets := by
    intro U V h h'
    filter_upwards [h,h'] with i hi hi'
    exact fun P Q l S w => ⟨hi P Q l S w,hi' P Q l S w⟩

theorem rows_iff {u : Scene → Prop} :
    (∀ᶠ D in rows X Z σ a b B C j, u D) ↔
    ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
      u ⟨σ i,Z i,P,Q,h,S,j⟩ := Iff.rfl

theorem rows_le (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (C : ℝ) (j : ℕ) :
    rows X Z σ a b B C j ≤ scenes (a/2) b (2*B) C j := by
  refine le_def.mpr fun U h => ?_
  have hu : ∀ᶠ D in scenes (a/2) b (2*B) C j, D ∈ U := h
  change ∀ᶠ D in rows X Z σ a b B C j, D ∈ U
  rw [rows_iff]
  filter_upwards [to_window hs.1 hn ha hb hB C,
    (tendsto_arrays (hn.control hs)).eventually (along_iff.mp hu)] with i hw he
  exact fun P Q l S w => he P Q l S (hw P Q l S w)

/-- One frequency range for each scalar degree. -/
def RowSharp (F : Filter Scene) (β : ℝ) : Prop :=
  ∀ s : ℕ, ∀ᶠ D in F, Sharp D (2*((s+1+2:ℕ):ℝ)) ((D.P:ℝ)^β)

theorem rows_sharp (hGRH : DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C) (j : ℕ) :
    ∃ β : ℝ, 0 < β ∧ RowSharp (rows X Z σ a b B C j) β := by
  obtain ⟨β,hβ,h⟩ := archimedean_power hGRH hs
  exact ⟨β,hβ,fun _ => rows_iff.mpr (h hn ha hb hB hC (by positivity) j)⟩

end LastBlock

end
end AffineElliott
end
