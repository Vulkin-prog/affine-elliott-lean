module

public import AffineElliott.PreimageGrid
public import AffineElliott.PreimageBasis
public import Chowla.Freeze.Model

/-! # Polynomial bounds for rational subgroups with the induced filtration -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Module OAI.Erdos3

def subDegree (d : ℕ) :=
  1 + gridDegree d 2 1 + lieDegree d (max 2 (solveDegree d 2)) + kernelDegree d 2

theorem subDegree_one (d : ℕ) : 1 ≤ (subDegree d:ℝ) := by
  exact_mod_cast (show 1 ≤ subDegree d by unfold subDegree;omega)

/- Adapted from Chowla.Freeze.Model, Vlado Vojdanovski, Apache-2.0. -/
variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

theorem fixed_subalgebra_selected (D : RationalFilteredNilmanifold L s d)
    (K : LieSubalgebra ℚ L) (v : ι → L)
    (hspan : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    {p : ℝ} (hp : 1 ≤ p) (hD : D.GeometryComplexityLE p)
    (hv : ∀ i k, rationalLogHeight (D.basis.repr (v i) k) ≤ p) :
    ∃ E : RationalFilteredNilmanifold K s (finrank ℚ K),
      E.filtration = D.filtration.restrictLieSubalgebra K ∧
      E.lattice = D.lattice.comap (NilpotentLieBCHGroup.map
        (hnil := (D.filtration.restrictLieSubalgebra K).lowerCentralSeries_eq_bot)
        K.incl) ∧
      E.GeometryComplexityLE ((subDegree d:ℝ)*p) ∧
      (∀ i k, rationalLogHeight (D.basis.repr (E.basis i : L) k) ≤ p+1) ∧
      ∀ i, ∃ j, (E.basis i : L) = v j := by
  classical
  let u : ι → K := fun i => ⟨v i, show v i ∈ K.toSubmodule by
    rw [← hspan]
    exact Submodule.subset_span (Set.mem_range_self i)⟩
  have hu : Submodule.span ℚ (Set.range u) = ⊤ := by
    apply Submodule.map_injective_of_injective K.toSubmodule.subtype_injective
    rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype,← Set.range_comp]
    exact hspan
  let H := ⌈Real.exp p⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp p
  let F := D.filtration.restrictLieSubalgebra K
  have hp' := zero_le_one.trans hp
  have hHp : (H:ℝ) ≤ exp (p+1) := ceil_exp_le_exp_add_one hp'
  have hd := (Fintype.card_fin d).le
  have hm := (lie_subalgebra_finrank_le D.basis K).trans hd
  have hn : Fintype.card (Fin (finrank ℚ K)) ≤ d := by simpa using hm
  have ht := Height.ceil hp
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range u)
  rw [hu,finrank_top] at hex
  obtain ⟨v',hv',hspan',hli⟩ := hex
  let b : Basis (Fin (finrank ℚ K)) ℚ K := Basis.mk hli (by rw [hspan'])
  have hsel (j) : ∃ i, (b j : L) = v i := by
    obtain ⟨i,hi⟩ := hv' j
    rw [show b j = v' j from Basis.mk_apply _ _ _,←hi]
    exact ⟨i,rfl⟩
  have hb (j k) : RationalHeightLE (D.basis.repr (b j : L) k) H := by
    obtain ⟨i,hi⟩ := hsel j
    rw [hi]
    exact rationalHeightLE_ceil_exp (hv i k)
  have hmat (i j) :
      RationalHeightLE (LinearMap.toMatrix b D.basis K.incl.toLinearMap i j) H := by
    rw [LinearMap.toMatrix_apply]
    exact hb j i
  have hinj : Function.Injective K.incl := fun _ _ h => Subtype.ext h
  obtain ⟨_,_,_,hc⟩ := exists_bounded_lie_embedding_retraction b D.basis K.incl hinj hH
    (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k)) hmat
  have hgrid : Height p 1 D.grid := by simpa [Height] using hD.2.1
  have hex :
      ∃ N : ℕ, 0 < N ∧ Height p (gridDegree d 2 1) N ∧
        scaledIntegerGrid N ⊆ bchSubgroupCoordinates b
          (D.lattice.comap (NilpotentLieBCHGroup.map (hnil := F.lowerCentralSeries_eq_bot) K.incl)) ∧
        bchSubgroupCoordinates b (D.lattice.comap
          (NilpotentLieBCHGroup.map (hnil := F.lowerCentralSeries_eq_bot) K.incl))
          ⊆ denominatorGrid N := by
    rw [bchSubgroupCoordinates_comap b D.basis K.incl D.lattice]
    exact preimage_grid _ (Matrix.mulVec_injective_iff.mp
      (basisMatrix_injective b D.basis K.incl.toLinearMap hinj)) hH D.grid_pos hmat _
      D.inner_grid D.outer_grid hp hd hn ht hgrid
  obtain ⟨N,hN,hNg,hin,hout⟩ := hex
  have hlayer (i : Fin (s+1)) :
      ∃ c : Basis (Fin (finrank ℚ (F.layer (i.val+1)))) ℚ (F.layer (i.val+1)),
        ∀ j k, rationalLogHeight (b.repr (c j : K) k) ≤ (kernelDegree d 2:ℝ)*p := by
    obtain ⟨c,hh⟩ := preimage_basis K.incl.toLinearMap (D.filtration.layer (i.val+1))
      b D.basis (D.layerBasis i) hH (fun k j => hb j k)
      (fun k j => rationalHeightLE_ceil_exp (hD.2.2.2 i j k)) hp hd ht
    exact ⟨c,hh⟩
  choose c hc' using hlayer
  let E : RationalFilteredNilmanifold K s (finrank ℚ K) :=
    { filtration := F
      basis := b
      layerBasis := c
      lattice := D.lattice.comap
        (NilpotentLieBCHGroup.map (hnil := F.lowerCentralSeries_eq_bot) K.incl)
      grid := N
      grid_pos := hN
      inner_grid := hin
      outer_grid := hout }
  have hbound := le_mul_of_one_le_left hp' (subDegree_one d)
  have hstruct := (ht.join (ht.solve hp hn) hp').lie hp hd
  have hh : (kernelDegree d 2:ℝ)*p ≤ (subDegree d:ℝ)*p :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by unfold subDegree;omega)) hp'
  exact ⟨E,rfl,rfl,⟨(Nat.cast_le.mpr hm).trans (hD.1.trans hbound),
    hNg.mono hp' (by unfold subDegree;omega),
    fun i j k => rationalLogHeight_le_of_height (hc i j k)
      (hstruct.mono hp' (by unfold subDegree;omega)),
    fun i j k => (hc' i j k).trans hh⟩,
    fun i k => rationalLogHeight_le_of_height (hb i k) hHp,hsel⟩

theorem fixed_subalgebra (D : RationalFilteredNilmanifold L s d)
    (K : LieSubalgebra ℚ L) (v : ι → L)
    (hspan : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    {p : ℝ} (hp : 1 ≤ p) (hD : D.GeometryComplexityLE p)
    (hv : ∀ i k, rationalLogHeight (D.basis.repr (v i) k) ≤ p) :
    ∃ E : RationalFilteredNilmanifold K s (finrank ℚ K),
      E.filtration = D.filtration.restrictLieSubalgebra K ∧
      E.lattice = D.lattice.comap (NilpotentLieBCHGroup.map
        (hnil := (D.filtration.restrictLieSubalgebra K).lowerCentralSeries_eq_bot)
        K.incl) ∧
      E.GeometryComplexityLE ((subDegree d:ℝ)*p) ∧
      ∀ i k, rationalLogHeight (D.basis.repr (E.basis i : L) k) ≤ p+1 := by
  obtain ⟨E,hF,hL,he,hb,_⟩ := fixed_subalgebra_selected D K v hspan hp hD hv
  exact ⟨E,hF,hL,he,hb⟩

end LastBlock

end
end AffineElliott
end
