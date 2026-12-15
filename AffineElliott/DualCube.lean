module

public import AffineElliott.Directional

/-! # Dual cube weights and their two-dilation estimate -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open OAI.Erdos3
open scoped BigOperators

variable {H : Type*} [AddCommGroup H] [Fintype H]

def faces (s : ℕ) := (univ : Finset (Fin s → Bool)).erase (fun _ => false)

theorem faces_card (s : ℕ) : #(faces s) = 2^s-1 := by
  rw [faces,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fun]
  simp

def cubeFace {s : ℕ} (F : H → ℂ) (x : H) (u : Fin s → H) (e : Fin s → Bool) :=
  conjugationPower (booleanWeight e) (F (x + cubeShift u e))

/-- The normalized cube test with its initial vertex omitted. -/
def dualCube (s : ℕ) (F : H → ℂ) (x : H) :=
  𝔼 u : Fin s → H, ∏ e ∈ faces s, cubeFace F x u e

theorem dualCube_disk (s : ℕ) {F : H → ℂ} (h : ∀ x, ‖F x‖ ≤ 1) (x : H) :
    ‖dualCube s F x‖ ≤ 1 := by
  apply (RCLike.norm_expect_le (K:=ℂ)).trans
  refine Finset.expect_le univ_nonempty (fun u _ => ?_)
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun e _ => ?_)
  rw [cubeFace,conjugationPower_norm]
  exact h _

theorem dualCube_identity (s : ℕ) (F : H → ℂ) :
    gowersMoment s F = 𝔼 x, F x * dualCube s F x := by
  rw [gowersMoment_eq_cubeAverage,cubeAverage_eq_expect_tuple,Finset.expect_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [dualCube,mul_expect]
  refine Finset.expect_congr rfl fun u _ => ?_
  rw [cubeProduct_eq_boolean_product]
  change (∏ e, cubeFace F x u e) = _
  rw [← mul_prod_erase _ _ (mem_univ (fun _ => false))]
  congr 1
  simp [cubeFace,booleanWeight,cubeShift,conjugationPower]

namespace Dual
variable {s : ℕ}

abbrev Steps (s : ℕ) (H : Type*) := (Fin s → H) × (Fin s → H)

def side (e : Bool) (u : Steps s H) := if e then u.2 else u.1

def factor (F : H → ℂ) (p : Bool → ℕ) (c : Bool → H)
    (b : Bool × (Fin s → Bool)) (z : H × Steps s H) : ℂ :=
  let g := cubeFace F (p b.1 • z.1 + c b.1) (side b.1 z.2) b.2
  if b.1 then star g else g

def adjust (p : ℕ) (i : Fin s) (t : H) := fun j => if j = i then -(p • t) else 0

def move (p : ℕ) (i : Fin s) : H →+ H × Steps s H where
  toFun t := (t,adjust p i t,adjust p i t)
  map_zero' := by
    ext <;> simp [adjust]
  map_add' t u := by
    ext <;> simp [adjust,smul_add,ite_add_ite,add_comm]

omit [Fintype H] in
theorem shift_move (p : ℕ) {i : Fin s} {e : Fin s → Bool} (hi : e i = true)
    (t : H) (u : Fin s → H) : cubeShift (u + adjust p i t) e = cubeShift u e + -(p • t) := by
  simp only [cubeShift,Pi.add_apply,adjust]
  have he (j : Fin s) : (if e j then u j + (if j = i then -(p • t) else 0) else 0) =
      (if e j then u j else 0) + (if j = i then -(p • t) else 0) := by
    by_cases h : j = i
    · simp [h,hi]
    simp [h]
  simp only [he,sum_add_distrib]
  simp

omit [Fintype H] in
theorem kill {F : H → ℂ} (hF : ∀ x, ‖F x‖ ≤ 1) (p : Bool → ℕ) (c : Bool → H) :
    Killable (univ ×ˢ faces s) (factor F p c) := by
  rintro ⟨b,e⟩ h
  have hn := (mem_erase.mp (mem_product.mp h).2).1
  obtain ⟨i,hi⟩ : ∃ i, e i = true := by
    by_contra! hu
    exact hn (funext fun j => by simpa using hu j)
  refine ⟨fun z => ?_,move (p b) i,fun _ => rfl,?_⟩
  · cases b <;> simp [factor,cubeFace,conjugationPower_norm,hF]
  rintro ⟨x,u⟩ t
  have he : p b • (x+t) + c b + cubeShift (side b u + adjust (p b) i t) e =
      p b • x + c b + cubeShift (side b u) e := by
    rw [shift_move _ hi,smul_add]
    abel
  cases b <;> simp [side] at he <;> simp [factor,move,cubeFace,side,he]

theorem factorization (F G : H → ℂ) (p : Bool → ℕ) (c : Bool → H) :
    directionalTest (univ ×ˢ faces s) G (factor F p c) =
      𝔼 x, G x * (dualCube s F (p false • x + c false) *
        star (dualCube s F (p true • x + c true))) := by
  rw [directionalTest,← univ_product_univ,expect_product]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [← univ_product_univ,expect_product,dualCube,dualCube,← expect_star,expect_mul]
  simp only [mul_expect]
  refine Finset.expect_congr rfl fun u _ => Finset.expect_congr rfl fun v _ => ?_
  rw [prod_product]
  simp [factor,side,star_prod,mul_comm]

end Dual

def pairOrder (s : ℕ) := 2 * (2^s - 1)

theorem pairOrder_pos (d : ℕ) : 0 < pairOrder (d+1) := by
  have : 1 < 2^(d+1) := one_lt_pow₀ (by norm_num) (by omega)
  unfold pairOrder
  omega

/-- The common-support factor stays undilated. The other two cubes can
be evaluated in the same cyclic group as the original norm. -/
theorem dualCube_pair (d : ℕ) (p q : ℕ) (u v : H) (G : H → ℂ)
    {F : H → ℂ} (hf : ∀ x, ‖F x‖ ≤ 1) :
    ‖𝔼 x, G x * (dualCube (d+1) F (p • x + u) *
      star (dualCube (d+1) F (q • x + v)))‖ ≤ gowersNorm (pairOrder (d+1)) G := by
  let r := pairOrder (d+1)-1
  have hr : pairOrder (d+1) = r+1 := (Nat.sub_add_cancel (pairOrder_pos d)).symm
  let a := fun b : Bool => if b then q else p
  let c := fun b : Bool => if b then v else u
  have eq := Dual.factorization (s:=d+1) F G a c
  simp only [a,c,Bool.false_eq_true,ite_false,ite_true] at eq
  rw [hr,← eq]
  apply directional_bound _ G (Dual.kill hf a c)
  rw [card_product,card_univ,Fintype.card_bool,faces_card,← hr]
  rfl

end
end AffineElliott
end
