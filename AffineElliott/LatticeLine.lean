module

public import AffineElliott.LatticeLift

/-! # Eliminating nonparallel integral forms over a large prime field -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open OAI.Erdos3 Chowla.LinearForms
variable {ι J : Type} [Fintype ι] [Fintype J] {q H : ℕ} {B x : ℝ}
    {u w : ι → ℤ} {v d : J → ι → ℤ} {g : J → ℤ → ℂ} {f : (ι → ℤ) → ℂ}

theorem reduce_dot (q : ℕ) (u v : ι → ℤ) :
    reduce q u ⬝ᵥ reduce q v = ((u ⬝ᵥ v:ℤ) : ZMod q) := by simp [dotProduct,reduce]

omit [Fintype ι] in
theorem reduce_nsmul (q k : ℕ) (w : ι → ℤ) :
    reduce q (k • w) = (k : ZMod q) • reduce q w := by
  ext j
  simp [reduce]

theorem small_nonzero {z : ℤ} (hz : z ≠ 0) (hq : 2*|z| < (q:ℤ)) [NeZero q] :
    (z:ZMod q) ≠ 0 := by
  intro h
  have hc := (centered_of_small hq).val
  rw [h,ZMod.valMinAbs_zero] at hc
  exact hz hc.symm

variable [Fact q.Prime]

def ray (a : ZMod q) (u w : ι → ℤ) : ZMod q →+ (ι → ZMod q) where
  toFun t := (t / (a * ((u ⬝ᵥ w:ℤ):ZMod q))) • reduce q w
  map_zero' := by simp
  map_add' x y := by rw [add_div,add_smul]

theorem ray_step {a : ZMod q} (ha : a ≠ 0) (hw : ((u ⬝ᵥ w:ℤ):ZMod q) ≠ 0)
    (b : ZMod q) (x : ι → ZMod q) (t : ZMod q) :
    a * (reduce q u ⬝ᵥ (x + ray a u w t)) + b =
      a * (reduce q u ⬝ᵥ x) + b + t := by
  simp only [ray,AddMonoidHom.coe_mk,ZeroHom.coe_mk,dotProduct_add,dotProduct_smul,
    reduce_dot,smul_eq_mul]
  field_simp
  ring

theorem ray_zero (a : ZMod q) {v : ι → ℤ} (h : v ⬝ᵥ w = 0)
    (x : ι → ZMod q) (t : ZMod q) :
    reduce q v ⬝ᵥ (x + ray a u w t) = reduce q v ⬝ᵥ x := by
  simp [ray,dotProduct_add,dotProduct_smul,reduce_dot,h]

def liftedProduct (q : ℕ) (v : J → ι → ℤ) (g : J → ℤ → ℂ)
    (x : ι → ZMod q) := ∏ j, g j (reduce q (v j) ⬝ᵥ x).valMinAbs

theorem line_sum (a b : ZMod q) (ha : a ≠ 0)
    (hw : ((u ⬝ᵥ w:ℤ):ZMod q) ≠ 0)
    (hd : ∀ j, ((u ⬝ᵥ d j:ℤ):ZMod q) ≠ 0) (hz : ∀ j, v j ⬝ᵥ d j = 0)
    (D : (ι → ZMod q) → ℂ) (hD : ∀ x, ‖D x‖ ≤ 1)
    (hg : ∀ j z, ‖g j z‖ ≤ 1) (F : ZMod q → ℂ) (hH : H ≤ q) :
    ‖∑ k ∈ range H, ∑ x : ι → ZMod q, D (x + reduce q (k • w)) *
      (F (a * (reduce q u ⬝ᵥ x) + b) * liftedProduct q v g x)‖ ≤
      (q:ℝ)^Fintype.card ι * (q:ℝ) * gowersNorm (Fintype.card J+2) F := by
  let T := fun k : ℕ => (k:ZMod q) * (a * ((u ⬝ᵥ w:ℤ):ZMod q))
  have hi : Set.InjOn T (range H) := by
    intro i h₁ j h₂ he
    have h₃ : (i:ZMod q) = j := mul_right_cancel₀ (mul_ne_zero ha hw) he
    have hh := congrArg ZMod.val h₃
    rwa [ZMod.val_natCast_of_lt ((mem_range.mp h₁).trans_le hH),
      ZMod.val_natCast_of_lt ((mem_range.mp h₂).trans_le hH)] at hh
  have he (k : ℕ) : ray a u w (T k) = reduce q (k • w) := by
    simp only [ray,AddMonoidHom.coe_mk,ZeroHom.coe_mk,T,mul_div_cancel_right₀ _
      (mul_ne_zero ha hw),reduce_nsmul]
  let L := fun x => a * (reduce q u ⬝ᵥ x) + b
  let A := fun j (x : ι → ZMod q) => g j (reduce q (v j) ⬝ᵥ x).valMinAbs
  have h := shift_sum L F D ((range H).image T) (ray a u w)
    (fun j => ray a u (d j)) A (ray_step ha hw b) (fun j => ray_step ha (hd j) b)
    hD (fun j _ => hg j _) (fun j x t => by unfold A; rw [ray_zero _ (hz j)])
  rw [sum_image hi] at h
  simpa only [he,L,A,liftedProduct,Fintype.card_fun,ZMod.card,Nat.cast_pow] using h

theorem lattice_line_sum (a b : ZMod q) (ha : a ≠ 0)
    (hw : ((u ⬝ᵥ w:ℤ):ZMod q) ≠ 0)
    (hd : ∀ j, ((u ⬝ᵥ d j:ℤ):ZMod q) ≠ 0) (hz : ∀ j, v j ⬝ᵥ d j = 0)
    (hx : 0 < x) (hf : Confined x B f) (hq : 2*B*x < q) (hf' : ∀ p, ‖f p‖ ≤ 1)
    (hg : ∀ j z, ‖g j z‖ ≤ 1) (F : ZMod q → ℂ) (hH : H ≤ q) :
    ‖∑ k ∈ range H, latticeMean x (fun p => f (p+k • w) *
      (F (a * (reduce q u ⬝ᵥ reduce q p) + b) * liftedProduct q v g (reduce q p)))‖ ≤
      (q:ℝ)^Fintype.card ι * (q:ℝ) * gowersNorm (Fintype.card J+2) F / x^Fintype.card ι := by
  let E := fun r : ι → ZMod q => F (a * (reduce q u ⬝ᵥ r) + b) * liftedProduct q v g r
  have he (k : ℕ) := shift_lift (k • w) E hx hf hq
  simp only [E] at he
  simp only [latticeMean,he,← sum_div,norm_div,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg hx.le]
  exact div_le_div_of_nonneg_right (line_sum a b ha hw hd hz (fun v => f (center v))
    (fun _ => hf' _) hg F hH) (by positivity)

end Directions

end
end AffineElliott
end
