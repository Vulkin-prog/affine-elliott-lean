module

public import AffineElliott.Model

/-! # From tests of a single residue to finitely many moving cuts -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- The public information available at x is its residue and the answers
to the threshold questions in D. -/
def sameSlice (P : ℕ) (D : Finset ℕ) (x y : ℕ) :=
  x ≡ y [MOD P] ∧ ∀ d ∈ D, x ≤ d ↔ y ≤ d

theorem sameSlice_mono {P x y : ℕ} {D E : Finset ℕ} (h : sameSlice P D x y)
    (he : E ⊆ D) : sameSlice P E x y :=
  ⟨h.1,fun d hd => h.2 d (he hd)⟩

/-- A uniform bound on all residue-class prefixes through L. -/
def residueBound (g : ℕ → ℂ) (P L : ℕ) (b : ℝ) :=
  ∀ m ≤ L, ∀ a < P, ‖∑ x ∈ Ioc 0 m with x % P = a, g x‖ ≤ b

variable {g w : ℕ → ℂ} {P L l r : ℕ} {b : ℝ}

theorem residue_subinterval (hg : residueBound g P L b) (hl : l ≤ r) (hr : r ≤ L)
    {a : ℕ} (ha : a < P) : ‖∑ x ∈ Ioc l r with x % P = a, g x‖ ≤ 2*b := by
  have he := sum_Ioc_consecutive (fun x => if x % P = a then g x else 0) (Nat.zero_le l) hl
  have hu := hg r hr a ha
  have hv := hg l (hl.trans hr) a ha
  simp only [sum_filter] at hu hv ⊢
  rw [eq_sub_of_add_eq' he,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hu hv)

theorem residue_weighted (hP : 0 < P) (hg : residueBound g P L b) (hl : l ≤ r)
    (hr : r ≤ L) (hw : ∀ x, ‖w x‖ ≤ 1)
    (hw' : ∀ x ∈ Ioc l r, ∀ y ∈ Ioc l r, x ≡ y [MOD P] → w x = w y) :
    ‖∑ x ∈ Ioc l r, g x * w x‖ ≤ P * (2*b) := by
  have hm : ∀ x ∈ Ioc l r, x % P ∈ range P := fun _ _ => mem_range.mpr (Nat.mod_lt _ hP)
  rw [← sum_fiberwise_of_maps_to hm]
  refine (norm_sum_le _ _).trans ?_
  suffices ∀ a ∈ range P, ‖∑ x ∈ Ioc l r with x % P = a, g x * w x‖ ≤ 2*b by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ this
  intro a ha
  have hh := residue_subinterval hg hl hr (mem_range.mp ha)
  by_cases hz : ((Ioc l r).filter (fun x => x % P = a)).Nonempty
  · obtain ⟨y,hy⟩ := hz
    have he : (∑ x ∈ Ioc l r with x % P = a, g x * w x) =
        (∑ x ∈ Ioc l r with x % P = a, g x) * w y := by
      rw [sum_mul]
      refine sum_congr rfl (fun x hx => ?_)
      obtain ⟨hxl,hxa⟩ := mem_filter.mp hx
      obtain ⟨hyl,hya⟩ := mem_filter.mp hy
      rw [hw' x hxl y hyl (hxa.trans hya.symm)]
    rw [he,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw y)).trans hh
  · rw [not_nonempty_iff_eq_empty.mp hz,sum_empty,norm_zero]
    exact (norm_nonneg _).trans hh

/-- A fixed number of cuts suffices, independently of where they move.
The coarse factor exponential in their number is harmless in this limit. -/
theorem slice_bound (hP : 0 < P) (hg : residueBound g P L b)
    (hw : ∀ x, ‖w x‖ ≤ 1) (D : Finset ℕ) (hl : l ≤ r) (hr : r ≤ L)
    (hw' : ∀ x ∈ Ioc l r, ∀ y ∈ Ioc l r, sameSlice P D x y → w x = w y) :
    ‖∑ x ∈ Ioc l r, g x * w x‖ ≤ 2^D.card * (P * (2*b)) := by
  induction D using Finset.induction_on generalizing l r with
  | empty =>
    rw [card_empty,pow_zero,one_mul]
    exact residue_weighted hP hg hl hr hw (fun x hx y hy h =>
      hw' x hx y hy ⟨h,by simp⟩)
  | @insert d D hd ih =>
    let m := max l (min d r)
    have hm : l ≤ m := le_max_left _ _
    have hn : m ≤ r := max_le hl (min_le_right _ _)
    have h₁ := ih hm (hn.trans hr) (by
      intro x hx y hy he
      simp only [mem_Ioc] at hx hy
      apply hw' x (mem_Ioc.mpr ⟨hx.1,hx.2.trans hn⟩) y (mem_Ioc.mpr ⟨hy.1,hy.2.trans hn⟩)
      refine ⟨he.1,?_⟩
      rw [forall_mem_insert]
      refine ⟨?_,he.2⟩
      unfold m at *
      omega)
    have h₂ := ih hn hr (by
      intro x hx y hy he
      simp only [mem_Ioc] at hx hy
      apply hw' x (mem_Ioc.mpr ⟨hm.trans_lt hx.1,hx.2⟩) y (mem_Ioc.mpr ⟨hm.trans_lt hy.1,hy.2⟩)
      refine ⟨he.1,?_⟩
      rw [forall_mem_insert]
      refine ⟨?_,he.2⟩
      unfold m at *
      omega)
    rw [← sum_Ioc_consecutive _ hm hn, card_insert_of_notMem hd,pow_succ]
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (by linarith))

end
end AffineElliott
end
