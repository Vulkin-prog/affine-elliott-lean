module

public import AffineElliott.HeightRules
public import Chowla.Terminal.Line

/-! # A basis and a frequency kernel of polynomial height -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open OAI.Erdos3 Module Chowla.Terminal.Center
variable {s d : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℚ L]

/- Adapted from Chowla.Terminal.Center and Chowla.Terminal.Line by
Vlado Vojdanovski (ordinary-chowla, Apache-2.0). The dimensions no longer
grow with the logarithmic height of the rational data. -/
theorem fixed_basis (D : RationalFilteredNilmanifold L s d) {p : ℝ} (hp : 1 ≤ p)
    (hD : D.GeometryComplexityLE p) :
    ∃ (r : ℕ) (v : Fin r → L), r ≤ d ∧ (∀ i (w : L), ⁅v i,w⁆ = 0) ∧
      (∀ i j, rationalLogHeight (D.basis.repr (v i) j) ≤ (kernelDegree (d*d) 2:ℝ)*p) ∧
      (∀ w : L, (∀ y : L, ⁅w,y⁆ = 0) → w ∈ Submodule.span ℚ (Set.range v)) ∧
      LinearIndependent ℚ v := by
  let e := D.basis
  let A := adjoint e
  let K := LinearMap.ker A.mulVecLin
  have h₁ : ∀ i j, RationalHeightLE (A i j) ⌈exp p⌉₊ :=
    fun i j => rationalHeightLE_ceil_exp (hD.2.2.1 j i.1 i.2)
  obtain ⟨r,hr,b,hb⟩ := exists_bounded_rational_kernel_basis A (one_le_ceil_exp p) h₁
  rw [Fintype.card_prod,Fintype.card_fin] at hr
  have hc := (Height.ceil hp).kernel hp hr
  let f := e.equivFun.symm.toLinearMap.comp K.subtype
  have he (x : K) : e.equivFun (f x) = x.val := e.equivFun.apply_symm_apply _
  have hin : Function.Injective f := e.equivFun.symm.injective.comp K.subtype_injective
  refine ⟨Module.finrank ℚ K, f ∘ b, ?_, ?_, ?_, ?_, b.linearIndependent.map' f
    (LinearMap.ker_eq_bot.mpr hin)⟩
  · simpa only [Module.finrank_pi,Fintype.card_fin] using K.finrank_le
  · intro i
    apply (adjoint_ker e _).mp
    rw [Function.comp_apply,he]
    exact (b i).property
  · intro i j
    change rationalLogHeight (e.equivFun (f (b i)) j) ≤ _
    rw [he]
    exact rationalLogHeight_le_of_height (hb i j) hc
  · intro w hw
    let x : K := ⟨e.equivFun w,(adjoint_ker e w).mpr hw⟩
    rw [Set.range_comp,← Submodule.map_span,b.span_eq]
    exact ⟨x,Submodule.mem_top,e.equivFun.symm_apply_apply w⟩


theorem fixed_line (e : Basis (Fin d) ℚ L) {p : ℝ} (hp : 1 ≤ p) {r : ℕ} (hr : 2 ≤ r)
    (v : Fin r → L) (hc : ∀ i (w : L), ⁅v i,w⁆ = 0)
    (hv : ∀ i j, rationalLogHeight (e.repr (v i) j) ≤ p)
    (hl : LinearIndependent ℚ v) (k : Fin r → ℤ) (hk : ∀ i, |(k i : ℝ)| ≤ exp p)
    (m : Fin r → ℕ) (hm : ∀ i, 0 < m i) (hm' : ∀ i, (m i : ℝ) ≤ exp p) :
    ∃ z : L, z ≠ 0 ∧ (∀ y : L, ⁅z,y⁆ = 0) ∧
      (∀ j, rationalLogHeight (e.repr z j) ≤ 14*p) ∧
      ∃ c : Fin r → ℤ, z = ∑ i, (c i:ℚ) • ((m i:ℚ) • v i) ∧
        (∑ i, c i*k i) = 0 := by
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  obtain ⟨a,b,hne,hab,ha,hb⟩ := relation _ _ hp (hk i) (hk j)
  let c (t : Fin r) : ℤ := (if i = t then a else 0) + (if j = t then b else 0)
  let z : L := ∑ t, (c t:ℚ) • ((m t:ℚ) • v t)
  have eq : z = (a:ℚ) • ((m i:ℚ) • v i) + (b:ℚ) • ((m j:ℚ) • v j) := by
    simp [z,c,add_smul,Finset.sum_add_distrib,ite_smul]
  refine ⟨z,?_,?_,?_,c,rfl,?_⟩
  · intro hz
    have h : ∑ t, (c t * (m t:ℚ)) • v t = 0 := by
      simp only [z,← mul_smul] at hz
      exact hz
    have h₀ (t : Fin r) : c t = 0 := by
      have h₁ := Fintype.linearIndependent_iff.mp hl _ h t
      have ht : (m t:ℚ) ≠ 0 := by exact_mod_cast (hm t).ne'
      exact_mod_cast (mul_eq_zero.mp h₁).resolve_right ht
    exact hne.elim (fun hn => hn (by simpa [c,hij.symm] using h₀ i))
      (fun hn => hn (by simpa [c,hij] using h₀ j))
  · intro y
    rw [eq]
    simp only [add_lie,smul_lie,hc,smul_zero,add_zero]
  · intro t
    have hM (i : Fin r) : RationalHeightLE (m i:ℚ) ⌈exp p⌉₊ := by
      simpa using int_height (m i) (p:=p) (by simpa using hm' i)
    rw [eq,map_add,map_smul,map_smul,map_smul,map_smul]
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    exact rationalLogHeight_le_of_height
      (((int_height a ha).mul ((hM i).mul (rationalHeightLE_ceil_exp (hv i t)))).add
        ((int_height b hb).mul ((hM j).mul (rationalHeightLE_ceil_exp (hv j t)))))
      (by
        have h := Height.ceil hp
        have he := ((Height.bound hp (le_refl 2)).mul (h.mul (h.mul h))).mul (h.mul (h.mul h))
        unfold Height at he
        norm_num at he
        push_cast
        exact he)
  · simpa [c,add_mul,Finset.sum_add_distrib,ite_mul] using hab


end LastBlock

end
end AffineElliott
end
