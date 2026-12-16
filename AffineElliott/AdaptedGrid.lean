module

public import AffineElliott.LieHeights
public import Chowla.Adapted.Many

/-! # Polynomial control of an adapted basis and its lattice -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Adapted Chowla.Direct Chowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open scoped TensorProduct NNReal
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ} {p q : ℝ}
variable {D : RationalFilteredNilmanifold L s d}

def adaptedDegree (d : ℕ) := 1 + gridDegree d (solveDegree d 2) 1 +
  lieDegree d (max 2 (solveDegree d 2)) + ((d+d+1)+(1+max 2 1))

theorem adaptedDegree_one (d : ℕ) : 1 ≤ (adaptedDegree d:ℝ) := by
  exact_mod_cast (show 1 ≤ adaptedDegree d by unfold adaptedDegree; omega)

/-- The choice of adapted basis is independent of all subsequent observables. -/
structure BasisGrid (D : RationalFilteredNilmanifold L s d) (p : ℝ) where
  A : Control D p d
  one : 1 ≤ p
  grid : ℕ
  pos : 0 < grid
  bound : Height p (adaptedDegree d) grid
  inner : scaledIntegerGrid grid ⊆ bchSubgroupCoordinates A.basis D.lattice
  outer : bchSubgroupCoordinates A.basis D.lattice ⊆ denominatorGrid grid

theorem basis_grid (hp : 1 ≤ p) (hD : D.GeometryComplexityLE p) :
    Nonempty (BasisGrid D p) := by
  have hp' := zero_le_one.trans hp
  obtain ⟨A⟩ := exists_control D hp' hD
  let φ := (LieHom.id : L →ₗ⁅ℚ⁆ L)
  let F := LinearMap.toMatrix D.basis A.basis φ.toLinearMap
  have hF (i j) : RationalHeightLE (F i j) (rationalSolveHeight d ⌈exp p⌉₊) := by
    unfold F
    rw [LinearMap.toMatrix_apply]
    exact A.backward j i
  have hgrid : Height p 1 D.grid := by simpa [Height] using hD.2.1
  have hd := (Fintype.card_fin d).le
  have hh := (Height.ceil hp).solve hp (le_refl d)
  obtain ⟨l,hl,hl',hin,hout⟩ :=
    image_grid F (basisMatrix_surjective D.basis A.basis φ.toLinearMap Function.surjective_id)
      (rationalSolveHeight_pos d (one_le_ceil_exp p)) D.grid_pos hF _ D.inner_grid D.outer_grid
      hp hd hd hh hgrid
  have hid : NilpotentLieBCHGroup.map (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot) φ = MonoidHom.id _ := by
    ext g
    rfl
  have he : bchSubgroupCoordinates A.basis D.lattice =
      F.mulVec '' bchSubgroupCoordinates D.basis D.lattice := by
    simpa only [hid,Subgroup.map_id] using bchSubgroupCoordinates_map
      (hM:=D.filtration.lowerCentralSeries_eq_bot) D.basis A.basis φ D.lattice
  rw [← he] at hin hout
  exact ⟨⟨A,hp,l,hl,hl'.mono hp' (by unfold adaptedDegree;omega),hin,hout⟩⟩

namespace BasisGrid
variable (B : BasisGrid D p)

def model : RationalFilteredNilmanifold L s d :=
  D.filtration.ofAdaptedBasis B.A.basis B.A.weight B.A.layers D.lattice
    B.grid B.pos B.inner B.outer

theorem geometry : B.model.GeometryComplexityLE ((adaptedDegree d:ℝ)*p) := by
  have hp := B.one
  have hp' := zero_le_one.trans hp
  have hle := le_mul_of_one_le_left hp' (adaptedDegree_one d)
  have h₀ := B.A.original
  refine D.filtration.ofAdaptedBasis_geometry B.A.basis B.A.weight B.A.layers D.lattice
    B.grid B.pos B.inner B.outer (hp'.trans hle) (h₀.1.trans hle) B.bound ?_
  have hs := basis_change_structure_height D.basis B.A.basis (one_le_ceil_exp p) B.A.forward
    (fun i j k => rationalHeightLE_ceil_exp (h₀.2.2.1 i j k))
  have hh := Height.ceil hp
  have hd := (Fintype.card_fin d).le
  have h := (hh.join (hh.solve hp hd) hp').lie hp hd
  exact fun i j k => rationalLogHeight_le_of_height (hs i j k)
    (h.mono hp' (by unfold adaptedDegree;omega))

end BasisGrid
end LastBlock

end
end AffineElliott
end
