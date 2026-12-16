module

public import AffineElliott.LieHeights

/-! # Fixed-degree quotient geometry at polynomial cost -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Module OAI.Erdos3 Chowla.LocalLift
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ} {p : ℝ}

/- Adapted from Chowla.LocalLift.QuotientModel, Vlado Vojdanovski.
The generator count may be as large as d+1. All costs are linear in p. -/

def quotientDegree (d : ℕ) := 1 + kernelDegree (d+1) 2 +
  gridDegree (d+1) (kernelDegree (d+1) 2) 1 +
  structureDegree (d+1) 2 + coordinateDegree (d+1) (kernelDegree (d+1) 2) 2

theorem quotientDegree_one (d : ℕ) : 1 ≤ (quotientDegree d:ℝ) := by
  exact_mod_cast (show 1 ≤ quotientDegree d by unfold quotientDegree; omega)

private theorem basis_of_span {V : Type*} [AddCommGroup V] [Module ℚ V]
    {S : Set V} {U : Submodule ℚ V} (h : Submodule.span ℚ S = U)
    [FiniteDimensional ℚ V] :
    ∃ b : Basis (Fin (finrank ℚ U)) ℚ U, ∀ i, (b i : V) ∈ S := by
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ S
  rw [h] at hex
  obtain ⟨w,hw,hspan,hli⟩ := hex
  refine ⟨(Basis.span hli).map (LinearEquiv.ofEq _ _ hspan),?_⟩
  intro i
  simpa only [Basis.map_apply,LinearEquiv.coe_ofEq_apply,Basis.coe_span_apply] using hw i

theorem fixed_quotient (D : RationalFilteredNilmanifold L s d)
    {η : Type*} [Fintype η] (v : η → L) (I : LieIdeal ℚ L)
    (hdim : Fintype.card η ≤ d+1) (hI : Submodule.span ℚ (Set.range v) = I.toSubmodule)
    (hp : 1 ≤ p) (hD : D.GeometryComplexityLE p)
    (hv : ∀ j i, rationalLogHeight (D.basis.repr (v j) i) ≤ p) :
    ∃ n ≤ d, ∃ E : RationalFilteredNilmanifold (L ⧸ I) s n,
      E.filtration = quotientFiltration D.filtration I ∧
      E.lattice = D.lattice.map (NilpotentLieBCHGroup.mapOfSteps
        (hL := D.filtration.lowerCentralSeries_eq_bot)
        (hM := E.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I)) ∧
      E.GeometryComplexityLE ((quotientDegree d:ℝ)*p) ∧
      ∀ i j, rationalLogHeight (E.basis.repr (lieQuotientMap I (D.basis i)) j) ≤
        (quotientDegree d:ℝ)*p := by
  classical
  let H := ⌈exp p⌉₊
  let G := quotientFiltration D.filtration I
  let φ := lieQuotientMap I
  have hp' := zero_le_one.trans hp
  have hre : p ≤ (quotientDegree d:ℝ)*p := le_mul_of_one_le_left hp' (quotientDegree_one d)
  have hd : Fintype.card (Fin d) ≤ d+1 := by simp
  have hH : 1 ≤ H := one_le_ceil_exp p
  obtain ⟨t,ht,n,hn,b,D₀,S,hmat,_,hmat',_,hstr⟩ :=
    exists_bounded_lie_quotient_with_structure D.basis I v hI hH
      (fun i j => rationalHeightLE_ceil_exp (hv j i))
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
  have ht' := ht.trans hdim
  have hn' := hn.trans hd
  have hn'' : Fintype.card (Fin n) ≤ d+1 := by simpa using hn'
  have hproj (i j) :
      RationalHeightLE (LinearMap.toMatrix D.basis b φ.toLinearMap i j) (rationalKernelHeight t H) := by
    rw [hmat]; exact hmat' i j
  have hraw (i j) : RationalHeightLE (b.repr (φ (D.basis i)) j) (rationalKernelHeight t H) := by
    have h := hproj j i
    rw [LinearMap.toMatrix_apply] at h
    exact h
  have hden := (Height.ceil hp).kernel hp ht'
  have hgrid : Height p 1 D.grid := by simpa [Height] using hD.2.1
  have grid :
      ∃ l : ℕ, 0 < l ∧ Height p (gridDegree (d+1) (kernelDegree (d+1) 2) 1) l ∧
        scaledIntegerGrid l ⊆ bchSubgroupCoordinates b
          (D.lattice.map (NilpotentLieBCHGroup.map (hM := G.lowerCentralSeries_eq_bot) φ)) ∧
        bchSubgroupCoordinates b
          (D.lattice.map (NilpotentLieBCHGroup.map (hM := G.lowerCentralSeries_eq_bot) φ))
          ⊆ denominatorGrid l := by
    rw [bchSubgroupCoordinates_map D.basis b φ D.lattice]
    exact image_grid _ (basisMatrix_surjective D.basis b φ.toLinearMap (lieQuotientMap_surjective I))
      (rationalKernelHeight_pos _ hH) D.grid_pos hproj _ D.inner_grid D.outer_grid
      hp hd hn'' hden hgrid
  obtain ⟨l,hl,hlq,hin,hout⟩ := grid
  have : Module.Finite ℚ (L ⧸ I) := Module.Finite.of_basis b
  have layer (i : Fin (s+1)) :
      ∃ f : Basis (Fin (finrank ℚ (G.layer (i.val+1)))) ℚ (G.layer (i.val+1)),
        ∀ j k, rationalLogHeight (b.repr (f j : L ⧸ I) k) ≤ (quotientDegree d:ℝ)*p := by
    let U := D.filtration.layer (i.val+1)
    let m := φ.toLinearMap.comp U.subtype
    have hs : Submodule.span ℚ (m '' Set.range (D.layerBasis i)) = G.layer (i.val+1) := by
      rw [← Submodule.map_span,(D.layerBasis i).span_eq]
      rw [show m = _ from (rfl : m = φ.toLinearMap.comp U.subtype),
        Submodule.map_comp,Submodule.map_top,Submodule.range_subtype]
      rfl
    obtain ⟨f,hf⟩ := basis_of_span hs
    refine ⟨f,fun j k => ?_⟩
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := hf j
    rw [← ha]
    have he := linearMap_coordinate_height D.basis b φ.toLinearMap hraw (D.layerBasis i a)
      (fun r => rationalHeightLE_ceil_exp (hD.2.2.2 i a r)) k
    exact rationalLogHeight_le_of_height he
      ((hden.coord (Height.ceil hp) hp hd).mono hp' (by unfold quotientDegree;omega))
  choose f hf using layer
  let E : RationalFilteredNilmanifold (L ⧸ I) s n :=
    ⟨G,b,f,D.lattice.map (NilpotentLieBCHGroup.map φ),l,hl,hin,hout⟩
  have hnd : n ≤ d := by simpa using hn
  refine ⟨n,hnd,E,rfl,rfl,⟨(Nat.cast_le.mpr hnd).trans (hD.1.trans hre),
    hlq.mono hp' (by unfold quotientDegree;omega),?_,hf⟩,fun i j =>
    rationalLogHeight_le_of_height (hraw i j) (hden.mono hp' (by unfold quotientDegree;omega))⟩
  intro i j k
  have hq := (Height.ceil hp).quotient hp hd ht' hn'
  exact rationalLogHeight_le_of_height (hstr i j k) (hq.mono hp' (by unfold quotientDegree;omega))

end LastBlock

end
end AffineElliott
end
