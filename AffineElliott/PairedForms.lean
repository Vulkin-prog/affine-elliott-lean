module

public import AffineElliott.PairedLayers

/-! # Horizontal forms witnessing incompatible self-dilations -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla Chowla.Subdirect LieModule
namespace FH
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    {K : LieSubalgebra ℚ (Bool → L)} {p q j k n s : ℕ}

/-- Extend a functional through a linear map over the rationals. -/
theorem through {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (f : V →ₗ[ℚ] W) (χ : V →ₗ[ℚ] ℚ) (h : f.ker ≤ χ.ker) :
    ∃ g : W →ₗ[ℚ] ℚ, ∀ x, g (f x) = χ x := by
  let a := f.ker.liftQ χ h
  obtain ⟨g,hg⟩ := (a.comp f.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨g,fun x => ?_⟩
  have e := LinearMap.congr_fun hg (f.quotKerEquivRange (Submodule.Quotient.mk x))
  simp only [LinearMap.comp_apply,Submodule.subtype_apply,LinearEquiv.coe_toLinearMap,
    LinearMap.quotKerEquivRange_apply_mk,LinearEquiv.symm_apply_apply] at e
  exact e

def pairsModComm (K : LieSubalgebra ℚ (Bool → L)) :=
  K.toSubmodule ⊔ Submodule.pi Set.univ (fun _ : Bool => comm L)

theorem paired_of_mem {x : L} (hj : 0 < j) (hx : twin p q j x ∈ pairsModComm K) :
    x ∈ paired K p q 0 := by
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hx
  refine ⟨LieSubmodule.mem_top _,j,hj,u,hu,fun i => ?_⟩
  rw [← he,Pi.add_apply,sub_add_cancel_left]
  exact Submodule.neg_mem (comm L) ((Submodule.mem_pi.mp hv) i (Set.mem_univ _))

theorem separate_pairs (h : Submodule.span ℚ (paired K p q 0) ≠ ⊤) :
    ∃ χ : L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ Horizontal χ ∧
      ∀ j : ℕ, 0 < j → ∃ ψ : (Bool → L) →ₗ[ℚ] ℚ, pairsModComm K ≤ ψ.ker ∧
        ∀ x, ψ (twin p q j x) = χ x := by
  obtain ⟨χ,hχ,hc⟩ := separating_form _ h
  refine ⟨χ,hχ,(horizontal_iff _).mpr ?_,fun j hj => ?_⟩
  · intro x hx
    refine hc (Submodule.subset_span (paired_of_mem (j:=1) one_pos ?_))
    apply (show Submodule.pi Set.univ (fun _ : Bool => comm L) ≤ pairsModComm K from le_sup_right)
    exact Submodule.mem_pi.mpr (fun i _ => Submodule.smul_mem (comm L) _ hx)
  let U := pairsModComm K
  let f := U.mkQ.comp (twin p q j)
  have hf : f.ker ≤ χ.ker := by
    intro x hx
    have hx' : twin p q j x ∈ U := (Submodule.Quotient.mk_eq_zero U).mp hx
    exact hc (Submodule.subset_span (paired_of_mem hj hx'))
  obtain ⟨g,hg⟩ := through f χ hf
  refine ⟨g.comp U.mkQ,?_,hg⟩
  intro z hz
  rw [LinearMap.mem_ker,LinearMap.comp_apply,Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero U).mpr hz,map_zero]

def component (ψ : (Bool → L) →ₗ[ℚ] ℚ) (i : Bool) : L →ₗ[ℚ] ℚ :=
  ψ.comp (LinearMap.single ℚ (fun _ : Bool => L) i)

theorem component_horizontal {ψ : (Bool → L) →ₗ[ℚ] ℚ} (h : pairsModComm K ≤ ψ.ker) (i : Bool) :
    Horizontal (component ψ i) := by
  intro x y
  apply h
  apply (show Submodule.pi Set.univ (fun _ : Bool => comm L) ≤ pairsModComm K from le_sup_right)
  refine Submodule.mem_pi.mpr fun j _ => ?_
  change (Pi.single i ⁅x,y⁆ : Bool → L) j ∈ comm L
  by_cases hj : j = i
  · subst j
    rw [Pi.single_eq_same]
    exact mem_comm _ _
  · rw [Pi.single_eq_of_ne hj]
    exact Submodule.zero_mem _

theorem sum_component (ψ : (Bool → L) →ₗ[ℚ] ℚ) (y : Bool → L) :
    component ψ false (y false) + component ψ true (y true) = ψ y := by
  unfold component
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← map_add]
  congr 1
  funext i
  cases i <;> simp

/-- A separate pair of horizontal lifts is allowed at each degree.
The resulting form χ on the original Lie algebra is common to all degrees. -/
structure LiftAt (K : LieSubalgebra ℚ (Bool → L)) (p q j : ℕ)
    (χ α β : L →ₗ[ℚ] ℚ) : Prop where
  first : Horizontal α
  second : Horizontal β
  kills : ∀ z ∈ K, α (z false) + β (z true) = 0
  identity : ∀ x, (q:ℚ)^j * α x + (p:ℚ)^j * β x = χ x

theorem horizontal_lifts (h : Submodule.span ℚ (paired K p q 0) ≠ ⊤) :
    ∃ χ : L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ Horizontal χ ∧
      ∀ j : ℕ, 0 < j → ∃ α β, LiftAt K p q j χ α β := by
  obtain ⟨χ,hχ,hc,hs⟩ := separate_pairs h
  refine ⟨χ,hχ,hc,fun j hj => ?_⟩
  obtain ⟨ψ,hk,he⟩ := hs j hj
  refine ⟨component ψ false,component ψ true,component_horizontal hk _,
    component_horizontal hk _,?_,fun x => ?_⟩
  · intro z hz
    rw [sum_component]
    exact hk ((show K.toSubmodule ≤ pairsModComm K from le_sup_left) hz)
  have h' := (sum_component ψ (twin p q j x)).trans (he x)
  simpa only [twin_apply,coeff,Bool.false_eq_true,ite_false,ite_true,map_smul,smul_eq_mul] using h'

end FH

end
end AffineElliott
end
