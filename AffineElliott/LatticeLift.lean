module

public import AffineElliott.ShiftAveraging
public import AffineElliott.LatticeTest
public import AffineElliott.PatchInversion

/-! # Lifting compact lattice weights and normalized dyadic norms -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open MeasureTheory
variable {ι : Type} [Fintype ι] {B C x : ℝ} {X Y : ℕ → ℝ} {q : ℕ}
    {f g : (ι → ℤ) → ℂ} {U V : ℕ → (ι → ℤ) → ℂ}

open OAI.Erdos3 Chowla.LinearForms

def center (v : ι → ZMod q) : ι → ℤ := fun j => (v j).valMinAbs

omit [Fintype ι] in
theorem reduce_center (v : ι → ZMod q) : reduce q (center v) = v :=
  funext fun _ => ZMod.coe_valMinAbs _

omit [Fintype ι] in
theorem reduce_add (q : ℕ) (p t : ι → ℤ) :
    reduce q (p+t) = reduce q p + reduce q t := by ext; simp [reduce]

omit [Fintype ι] in
theorem reduce_sub (q : ℕ) (p t : ι → ℤ) :
    reduce q (p-t) = reduce q p - reduce q t := by ext; simp [reduce]

theorem center_scaled [NeZero q] {p : ι → ℤ} (hx : 0 < x) (h : ‖scaled x p‖ ≤ B)
    (hq : 2*B*x < q) : center (reduce q p) = p := by
  funext j
  apply Centered.val
  apply centered_of_small
  have h₀ := (norm_le_pi_norm _ j).trans h
  rw [scaled,Real.norm_eq_abs,abs_div,abs_of_pos hx,div_le_iff₀ hx] at h₀
  have h₁ : (2:ℝ) * |(p j:ℝ)| < (q:ℝ) := by linarith
  exact_mod_cast h₁

theorem shift_lift [NeZero q] (t : ι → ℤ) (D : (ι → ZMod q) → ℂ)
    (hx : 0 < x) (hf : Confined x B f) (hq : 2*B*x < q) :
    (∑ᶠ p, f (p+t) * D (reduce q p)) =
      ∑ v : ι → ZMod q, f (center (v+reduce q t)) * D v := by
  let e := fun v : ι → ZMod q => center (v+reduce q t) - t
  have he (v) : reduce q (e v) = v := by rw [show e v = _ from rfl,reduce_sub,reduce_center,add_sub_cancel_right]
  have hi : Function.Injective e := Function.LeftInverse.injective (g:=reduce q) he
  have hs : Function.support (fun p => f (p+t) * D (reduce q p)) ⊆
      ((univ.image e : Finset (ι → ℤ)) : Set (ι → ℤ)) := by
    intro p hp
    refine mem_image.mpr ⟨reduce q p,mem_univ _,?_⟩
    unfold e
    rw [← reduce_add,center_scaled hx (hf (p+t) (left_ne_zero_of_mul hp)) hq,add_sub_cancel_right]
  rw [finsum_eq_sum_of_support_subset _ hs,sum_image hi.injOn]
  refine sum_congr rfl fun v _ => ?_
  rw [he]
  simp only [e,sub_add_cancel]

def liftBlock (q : ℕ) (x : ℝ) (v : ℕ → ℂ) : ZMod q → ℂ :=
  restrictTo ((Ico (0:ℤ) (dyadSize x)).image (Int.castAddHom (ZMod q)))
    (fun z => v (⌈x⌉₊+z.valMinAbs.toNat))

theorem liftBlock_bound (q : ℕ) (x : ℝ) {v : ℕ → ℂ} (hv : ∀ m, ‖v m‖ ≤ 2)
    (z : ZMod q) : ‖liftBlock q x v z‖ ≤ 2 := by
  unfold liftBlock restrictTo
  split
  · exact hv _
  simp

theorem dyad_fits [NeZero q] (hx : 1 ≤ x) (hq : 8*x < q) :
    Fits q (Ico (0:ℤ) (dyadSize x)) := by
  apply fits_of_small
  intro z hz
  obtain ⟨hl,hu⟩ := mem_Ico.mp hz
  have hd : (dyadSize x:ℝ) ≤ 2*x := closedDyad_card hx
  have h : (4:ℝ) * (z:ℝ) < q := by
    have he : (z:ℝ) < (dyadSize x:ℝ) := by exact_mod_cast hu
    linarith
  rw [abs_of_nonneg hl]
  exact_mod_cast h

theorem liftBlock_eval [NeZero q] (hx : 4 ≤ x) (hq : 8*x < q)
    (v : ℕ → ℂ) {m : ℕ} (hm : m ∈ closedDyad x) :
    liftBlock q x v ((m : ZMod q) - ⌈x⌉₊) = v m := by
  rw [closedDyad_eq hx,mem_Ico] at hm
  have h : (m:ℤ) - ⌈x⌉₊ ∈ Ico (0:ℤ) (dyadSize x) := mem_Ico.mpr (by omega)
  have he : (m:ZMod q) - ⌈x⌉₊ = Int.castAddHom (ZMod q) ((m:ℤ) - ⌈x⌉₊) := by simp
  rw [he,liftBlock,restrictTo,ite_eq_left (mem_image_of_mem _ h),
    (dyad_fits (by linarith) hq).lift_value h]
  exact congrArg v (by omega)

theorem liftBlock_gowers [NeZero q] (hx : 1 ≤ x) (hq : 8*x < q) (v : ℕ → ℂ) (s : ℕ) :
    gowersNorm (s+1) (liftBlock q x v) ≤ globalGowers (s+1) v x := by
  rw [liftBlock,(dyad_fits hx hq).restrict_lift (fun z => v (⌈x⌉₊+z.toNat))]
  exact (dyad_fits hx hq).gowersNorm_le (Nat.succ_pos _) (fun z => v (⌈x⌉₊+z.toNat))

end Directions

end
end AffineElliott
end
