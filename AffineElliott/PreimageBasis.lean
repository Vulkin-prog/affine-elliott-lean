module

public import AffineElliott.LieHeights
public import Chowla.Freeze.Comap

/-! # A polynomial bound for bases of inverse images -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Module OAI.Erdos3
open scoped Matrix
/- Adapted from Chowla.Freeze.Comap by Vlado Vojdanovski, Apache-2.0. -/
variable {ι κ τ L M : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
  [AddCommGroup L] [Module ℚ L] [AddCommGroup M] [Module ℚ M]

private def firstEquiv (F : M →ₗ[ℚ] L) (V : Submodule ℚ L) :
    LinearMap.ker (F.coprod V.subtype) ≃ₗ[ℚ] V.comap F where
  toFun x := ⟨x.val.1, by
    have hx : F x.val.1 + x.val.2.val = 0 := LinearMap.mem_ker.mp x.property
    change F x.val.1 ∈ V
    rw [eq_neg_of_add_eq_zero_left hx]
    exact V.neg_mem x.val.2.property⟩
  invFun x := ⟨(x.val,⟨-F x.val,V.neg_mem x.property⟩), by
    apply LinearMap.mem_ker.mpr
    exact add_neg_cancel _⟩
  left_inv x := by
    have hx : F x.val.1 + x.val.2.val = 0 := LinearMap.mem_ker.mp x.property
    exact Subtype.ext (Prod.ext rfl (Subtype.ext (eq_neg_of_add_eq_zero_right hx).symm))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem exists_kernel (b : Basis ι ℚ M) (e : Basis κ ℚ L) (T : M →ₗ[ℚ] L)
    {H : ℕ} (hH : 1 ≤ H) (hT : ∀ i j, RationalHeightLE (e.repr (T (b j)) i) H)
    {p : ℝ} {d a₀ : ℕ} (hp : 1 ≤ p) (hd : Fintype.card κ ≤ d)
    (hHp : Height p a₀ H) :
    ∃ c : Basis (Fin (finrank ℚ (LinearMap.ker T))) ℚ (LinearMap.ker T), ∀ j i,
      rationalLogHeight (b.repr (c j : M) i) ≤ (kernelDegree d a₀:ℝ)*p := by
  classical
  let A := LinearMap.toMatrix b e T
  have he : LinearMap.ker A.mulVecLin = (LinearMap.ker T).comap b.equivFun.symm.toLinearMap := by
    ext x
    have hx : A *ᵥ x = e.equivFun (T (b.equivFun.symm x)) := by
      simpa only [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using
        LinearMap.toMatrix_mulVec_repr b e T (b.equivFun.symm x)
    simp only [Submodule.mem_comap, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    rw [hx]
    exact e.equivFun.map_eq_zero_iff
  let E := (LinearEquiv.ofEq _ _ he).trans (b.equivFun.symm.ofSubmodule' (LinearMap.ker T))
  obtain ⟨r,hr,c,hc⟩ := exists_bounded_rational_kernel_basis A hH
    (by simpa only [A,LinearMap.toMatrix_apply] using hT)
  let σ := finCongr E.finrank_eq
  refine ⟨(c.map E).reindex σ,fun j i => ?_⟩
  have hv : b.repr (E (c (σ.symm j)) : M) i = (c (σ.symm j) : ι → ℚ) i := by
    change b.repr (b.equivFun.symm (c (σ.symm j) : ι → ℚ)) i = _
    rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  simp only [Basis.reindex_apply,Basis.map_apply,hv]
  exact rationalLogHeight_le_of_height (hc _ _) (hHp.kernel hp (hr.trans hd))

theorem preimage_basis (F : M →ₗ[ℚ] L) (V : Submodule ℚ L) (b : Basis ι ℚ M)
    (e : Basis κ ℚ L) (a : Basis τ ℚ V)
    {H : ℕ} (hH : 1 ≤ H) (hb : ∀ i j, RationalHeightLE (e.repr (F (b j)) i) H)
    (ha : ∀ i j, RationalHeightLE (e.repr (a j : L) i) H)
    {p : ℝ} {d a₀ : ℕ} (hp : 1 ≤ p) (hd : Fintype.card κ ≤ d)
    (hHp : Height p a₀ H) :
    ∃ c : Basis (Fin (finrank ℚ (V.comap F))) ℚ (V.comap F), ∀ j i,
      rationalLogHeight (b.repr (c j : M) i) ≤ (kernelDegree d a₀:ℝ)*p := by
  have hT : ∀ i j, RationalHeightLE
      (e.repr (F.coprod V.subtype ((b.prod a) j)) i) H := by
    intro i j
    change RationalHeightLE (e.repr (F ((b.prod a) j).1 + (((b.prod a) j).2 : L)) i) H
    cases j with
    | inl j =>
      rw [Basis.prod_apply_inl_fst,Basis.prod_apply_inl_snd,Submodule.coe_zero,add_zero]
      exact hb _ _
    | inr j =>
      rw [Basis.prod_apply_inr_fst,Basis.prod_apply_inr_snd,map_zero,zero_add]
      exact ha _ _
  obtain ⟨c,hc⟩ := exists_kernel (b.prod a) e (F.coprod V.subtype) hH hT hp hd hHp
  let E := firstEquiv F V
  let σ := finCongr E.finrank_eq
  refine ⟨(c.map E).reindex σ,fun j i => ?_⟩
  have hv := hc (σ.symm j) (.inl i)
  rw [Basis.prod_repr_inl] at hv
  simp only [Basis.reindex_apply,Basis.map_apply]
  exact hv

end LastBlock

end
end AffineElliott
end
