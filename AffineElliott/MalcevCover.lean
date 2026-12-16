module

public import AffineElliott.MalcevFiltration
public import OAI.Combinatorics.Progressions.Geometry.ConjugationCoordinates

/-! # A polynomial-cost BCH cover in the original basis -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Malcev
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open BCHCoordinates QuotientGroup LastBlock
open scoped TensorProduct BigOperators
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d k : ℕ}
  {e : Basis (Fin d) ℚ L} {p : ℝ}

/-- A quantitative rationality convention on the input Mal'cev basis.
This bounds the numerator and denominator of each structure constant. -/
def RationalAt (e : Basis (Fin d) ℚ L) (p : ℝ) : Prop :=
  ∀ i j r, rationalLogHeight (lieStructureConstants e i j r) ≤ p

def coeff (e : Basis (Fin d) ℚ L) (i j r : Fin d) : ℝ :=
  lieStructureConstants e i j r

theorem Flag.strict (he : Flag e) (i j r : Fin d) (h : r ≤ max i j) : coeff e i j r = 0 := by
  rw [coeff,he i j r h,Rat.cast_zero]

theorem base_constants (e : Basis (Fin d) ℚ L) :
    constants (e.baseChange ℝ) = coeff e := by
  funext i j r
  have h (a : Fin d) : (e.baseChange ℝ) a = rationalLieInclusion (e a) := by
    rw [Basis.baseChange_apply]; rfl
  rw [constants,h,h,←LieHom.map_lie]
  exact rationalLieInclusion_coordinates _ _ _

structure Standard (D : RationalFilteredNilmanifold L (step k d) d) : Prop where
  flag : Flag D.basis
  layers : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ weight k i})
  grid : bchSubgroupCoordinates D.basis D.lattice = scaledIntegerGrid D.grid
  closed : ClosedGrid (fun i j r => (D.grid:ℝ)*coeff D.basis i j r)

def coverCost (k d : ℕ) := Frame.gridCost (step k d) d + d + 1

theorem coverCost_one (k d : ℕ) : 1 ≤ (coverCost k d:ℝ) := by
  exact_mod_cast (show 1 ≤ coverCost k d by unfold coverCost; omega)

theorem cover (k : ℕ) (he : Flag e) (hp : 1 ≤ p) (hc : RationalAt e p) :
    ∃ D : RationalFilteredNilmanifold L (step k d) d,
      D.basis = e ∧ Standard D ∧ D.GeometryComplexityLE ((coverCost k d:ℝ)*p) := by
  let F := he.filtration k
  obtain ⟨B,hB,_,hb,hs⟩ := exists_bch_stable_integral_grid e F.lowerCentralSeries_eq_bot
    1 (by decide) (fun i j r => rationalHeightLE_ceil_exp (hc i j r))
  have hj (i : Fin (step k d+1)) := layer_basis e {t | i.val+1 ≤ weight k t}
    (F.layer (i.val+1)) rfl
  choose b hbase using hj
  let Γ := coordinateGridBCHSubgroup e B F.lowerCentralSeries_eq_bot hs
  have hg : bchSubgroupCoordinates e Γ = scaledIntegerGrid B :=
    coordinateGridBCHSubgroup_coordinates _ _ _ _
  let D : RationalFilteredNilmanifold L (step k d) d :=
    ⟨F,e,b,Γ,B,hB,hg.ge,fun _ hx => scaledIntegerGrid_mem_denominatorGrid _ _ (hg.le hx)⟩
  refine ⟨D,rfl,⟨he,fun _ => rfl,hg,?_⟩,?_⟩
  · let A : Frame D (weight k) :=
      ⟨Equiv.refl _,weight_mono k d,fun _ => rfl,B,hB,dvd_refl _,by
        simpa only [Basis.reindex_refl] using hs⟩
    have eq : A.c = (fun i j r => (D.grid:ℝ)*coeff D.basis i j r) := by
      funext i j r
      exact A.const_eq i j r
    rw [←eq]
    intro x y hx hy
    exact A.closed A.triangular (step_two k d) hx hy
  have hp' := zero_le_one.trans hp
  have hle : p ≤ (coverCost k d:ℝ)*p := le_mul_of_one_le_left hp' (coverCost_one k d)
  refine ⟨?_,?_,fun i j r => (hc i j r).trans hle,?_⟩
  · exact (show (d:ℝ) ≤ coverCost k d from by unfold coverCost;push_cast;linarith).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hp)
  · rw [Fintype.card_fin] at hb
    have hl : Height p (Frame.gridCost (step k d) d) B :=
      le_trans (Nat.cast_le.mpr hb)
        (((Height.bound hp (le_refl (bchIntegralDenominatorBound (step k d)))).mul
        ((Height.ceil hp).pow hp' (le_refl (d^3)))).mul (Height.bound hp (le_refl 1)))
    exact hl.mono hp' (by unfold coverCost;omega)
  intro i j r
  obtain ⟨l,hl⟩ := hbase i j
  change rationalLogHeight (e.repr (b i j) r) ≤ _
  rw [hl]
  by_cases h : l = r <;> simp [h,rationalLogHeight,hp'.trans hle]

end Malcev

end
end AffineElliott
end
