module

public import AffineElliott.MetricHeights
public import Chowla.Terminal.Pair

/-! # The alternatives on one edge at fixed-dimensional power cost -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Subdirect Chowla.Direct Chowla.Terminal Chowla.StepDrop Chowla.Pair
open LieModule Module OAI.Erdos3
open scoped TensorProduct

def formDegree (m : ℕ) := solveDegree m (bracketDegree 1 m 1)

def mapDegree (m : ℕ) := coordinateDegree m 1 (solveDegree m 1)

section
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m : ℕ} {p : ℝ}
  {e : Basis (Fin m) ℚ L} {ι : Type*} {K : LieSubalgebra ℚ (L × L)}
theorem fixed_alternatives (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (LieAlgebra.center ℚ L) = 1)
    (hp : 1 ≤ p)
    (hc : ∀ i j k, rationalLogHeight (lieStructureConstants e i j k) ≤ p)
    (v : ι → L × L) (h : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (hl : ∀ i j, rationalLogHeight (e.repr (v i).1 j) ≤ p)
    (hr : ∀ i j, rationalLogHeight (e.repr (v i).2 j) ≤ p) :
    (∃ χ, Obstruction K χ ∧ ∀ i, rationalLogHeight (χ (e i)) ≤ (formDegree m:ℝ)*p) ∨
      LeftCenter K ∨ RightCenter K ∨
      ∃ φ, Graph K φ ∧ (∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ (mapDegree m:ℝ)*p) ∧
        (∀ i j, rationalLogHeight (e.repr (φ.symm (e i)) j) ≤ (mapDegree m:ℝ)*p) := by
  let H := ⌊exp p⌋₊
  have hH : 1 ≤ H := Nat.le_floor (by simpa using Real.one_le_exp_iff.mpr (zero_le_one.trans hp))
  have hU : (H : ℝ) ≤ exp p := Nat.floor_le (exp_pos p).le
  have h₀ : Height p 1 H := by simpa [Height] using hU
  have hform : Height p (formDegree m) (formCost m H) :=
    (h₀.bracket hp (le_refl m) 1).solve hp (le_refl m)
  have hmap : Height p (mapDegree m) (mapCost m H) :=
    h₀.coord (h₀.solve hp (le_refl m)) hp (le_refl m)
  have hc' := fun i j k => (height_floor_exp _ _).mpr (hc i j k)
  rcases bounded_alternatives hnil hd hH hc' v h
      (fun i j => (height_floor_exp _ _).mpr (hl i j))
      (fun i j => (height_floor_exp _ _).mpr (hr i j)) with
      ⟨χ,hχ,hb⟩ | hl' | hr' | ⟨φ,hφ,h₁,h₂⟩
  · exact Or.inl ⟨χ,hχ,fun i => logHeight_le (hb i) hform⟩
  · exact Or.inr (Or.inl hl')
  · exact Or.inr (Or.inr (Or.inl hr'))
  · exact Or.inr (Or.inr (Or.inr ⟨φ,hφ,fun i j => logHeight_le (h₁ i j) hmap,
      fun i j => logHeight_le (h₂ i j) hmap⟩))

end

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d : ℕ} {p : ℝ}

theorem fixed_pair (G : Geometry s d)
    (hcent : Module.finrank ℚ (LieAlgebra.center ℚ G.L) = 1)
    (hp : 1 ≤ p) (hg : G.model.GeometryComplexityLE p)
    {K : LieSubalgebra ℚ (Bool → G.L)}
    (hK : Small (square G) K p) (he : Excludes K) :
    (∃ (i : Bool) (χ : G.L →ₗ[ℚ] ℚ), χ ≠ 0 ∧ Horizontal χ ∧
      (∀ j, rationalLogHeight (χ (G.model.basis j)) ≤ (formDegree d:ℝ)*p) ∧ Kills K i χ) ∨
    (∃ φ : G.L ≃ₗ⁅ℚ⁆ G.L, Identifies K φ ∧
      (∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ (mapDegree d:ℝ)*p) ∧
      (∀ i j, rationalLogHeight (G.model.basis.repr (φ.symm (G.model.basis i)) j) ≤ (mapDegree d:ℝ)*p)) := by
  obtain ⟨v,hv,hv'⟩ := hK
  have hs : Submodule.span ℚ (Set.range ((pair G.L).toLinearMap ∘ v)) =
      (K.map (pair G.L)).toSubmodule := by
    rw [Set.range_comp, ← Submodule.map_span,hv]
    rfl
  have hh (i : Bool) (l) (j : Fin d) :
      rationalLogHeight (G.model.basis.repr (v l i) j) ≤ p := by
    rw [← proj_rat G]
    exact hv' _ _
  rcases fixed_alternatives (e:=G.model.basis) G.model.filtration.lowerCentralSeries_eq_bot
      hcent hp hg.2.2.1 _ hs (hh false) (hh true) with
    ⟨χ,⟨hne,hhor,hk⟩,hχ⟩ | hl | hr | ⟨φ,hφ,h₁,h₂⟩
  · left
    rcases hk with h|h
    · exact ⟨false,χ,hne,hhor,hχ,kills_of_zero fun x hx => h _ _ ((mem_pair x).mpr hx)⟩
    · exact ⟨true,χ,hne,hhor,hχ,kills_of_zero fun x hx => h _ _ ((mem_pair x).mpr hx)⟩
  · exact (no_left he hl).elim
  · exact (no_right he hr).elim
  · exact Or.inr ⟨φ,identifies_of_graph hφ,h₁,h₂⟩

end LastBlock

end
end AffineElliott
end
