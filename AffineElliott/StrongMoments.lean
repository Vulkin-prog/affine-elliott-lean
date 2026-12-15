module

public import AffineElliott.WindowCapture
public import AffineElliott.OneSlow

/-! # Mixed moments at one strongly nonpretentious site -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH

variable {X : ℕ → ℝ} {s : ℕ → GeneralSite} {α : ℝ}

theorem mixed_marked_prefix {J : Finset ℕ} {k : ℕ} (g : Fin k ≃ ↥J)
    (s : GeneralSite) (C : Finset ℕ) (P r N : ℕ) :
    partialSum (markedRow (fun _ : Fin k => 1) (fun j => (g j).val)
      (fun j => s.choose (decide ((g j).val ∈ C))) (classMask P r)) N =
    ∑ x ∈ Ioc 0 N with x % P = r, mixedTerm s.value J C x := by
  rw [partialSum,show Icc 1 N = Ioc 0 N by ext x; simp only [mem_Icc,mem_Ioc]; omega]
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [markedRow,siteRow,classMask,ite_mul,one_mul,zero_mul]
  split
  · let f := fun j : ℕ => if j ∈ C then conj (s.value (x+j)) else s.value (x+j)
    have he := (Equiv.prod_comp g (fun j => f j.val)).trans (prod_coe_sort _ f)
    refine Eq.trans (prod_congr rfl fun j _ => ?_) he
    rw [GeneralSite.choose_value]
    by_cases h : (g j).val ∈ C <;>
      simp [f,h,lin] <;> rw [← Int.natCast_add,Int.toNat_natCast]
  rfl

theorem CentralStrong.moments (h : CentralStrong X s)
    (hGRH : DirichletLNonvanishingRightOfHalf)
    (hα : 0 < α) (hu : α ≤ 1) (hX : Tendsto X atTop atTop)
    (hs : ∀ᶠ i in atTop, (s i).admissible (X i) α) :
    PrefixMoments X (fun i => (s i).value) := by
  intro J hJ C P hP r _ t ht
  let g := (Fintype.equivFin ↥J).symm
  let a := fun _ : Fin (Fintype.card ↥J) => 1
  let b := fun j => ((g j).val:ℤ)
  let e := fun j => decide ((g j).val ∈ C)
  let S := fun i j => (s i).choose (e j)
  have hk : 0 < Fintype.card ↥J := by rw [Fintype.card_coe]; exact hJ.card_pos
  have ha : Forms a b := by
    refine ⟨hk,fun _ => one_pos,fun j l h => g.injective (Subtype.ext ?_)⟩
    simpa [beta,a,b] using h
  have hj := h.choose (e ⟨0,hk⟩)
  have hh := strong_marked_prefix hGRH ha hP hα hu hX (s:=S)
    (hs.mono fun i hi j => hi) (fun _ => class_weight P r) (j:=⟨0,hk⟩) hj ht
  exact hh.congr (Eventually.of_forall fun i => mixed_marked_prefix g (s i) C P r _)

theorem CentralStrong.transfer (h : CentralStrong X s) (hX : Tendsto X atTop atTop)
    {g : ℕ → PhaseSite} {C : ℝ}
    (he : ∀ᶠ i in atTop, (g i).cutoff = (s i).cutoff ∧
      distSq (g i).f (s i).f (s i).cutoff ≤ C) :
    CentralStrong X (fun i => (g i).general) := by
  intro B hB
  let A := max B (2*C + 2*B)
  have hA : B ≤ A := le_max_left _ _
  filter_upwards [h A (hB.trans hA),he,hX.eventually_ge_atTop 1] with i hh hi hx c hc
  apply hh c
  refine ⟨hc.1.trans hA,hc.2.1.trans (rpow_le_rpow_of_exponent_le hx hA),?_⟩
  have hd : distSq (g i).f (twist c.χ c.t) (g i).cutoff ≤ B := hc.2.2
  rw [hi.1] at hd
  exact (disk_triangle (s i).mult (g i).phase.1 (twist_disk c.χ c.t) (s i).cutoff).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hi.2 (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))).trans (le_max_right _ _))

theorem phase_neighbors (hGRH : DirichletLNonvanishingRightOfHalf)
    {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} (ha : Forms a b)
    (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hX : Tendsto X atTop atTop)
    {s : ℕ → Fin k → PhaseSite} (hy : ∀ j, Tendsto (fun i => (s i j).cutoff) atTop atTop)
    {w : ℕ → ℕ → ℂ} (hw : ∀ i, Weight M (w i))
    {I : ℕ → Finset ℕ} (hi : ∀ i, InScale (X i) (I i))
    {j : Fin k} (hs : ∀ᶠ i in atTop, (s i j).admissible (X i) α)
    (h : CentralStrong X (fun i => (s i j).general)) :
    negligible X (fun i => joint a b (fun l => (s i l).value) (w i) (I i)) := by
  exact negligible_of_tendsto hX (joint_vanish ha hM hX hi hw
    (F:=fun i l => (s i l).value) (fun i l => (s i l).bound)
    (ω:=fun i l => (s i l).f) (fun l => value_fixed (s:=fun i => s i l) (hy l))
    j (h.moments hGRH hα hu hX hs))

end
end AffineElliott
end
