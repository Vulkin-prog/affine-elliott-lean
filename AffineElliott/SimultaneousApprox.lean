module

public import AffineElliott.TwistKernel

/-! # Simultaneous return of finitely many phases by a box argument -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {H : ℕ} {x y S : ℝ}

def phaseBin (hH : 0 < H) (x : ℝ) : Fin H :=
  ⟨⌊Int.fract x * H⌋₊,(Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) (by positivity))).mpr
    (mul_lt_of_lt_one_left (Nat.cast_pos.mpr hH) (Int.fract_lt_one x))⟩

theorem phaseBin_dist (hH : 0 < H) (e : phaseBin hH x = phaseBin hH y) :
    |Int.fract x - Int.fract y| ≤ 1/(H:ℝ) := by
  have he : ⌊Int.fract x * H⌋₊ = ⌊Int.fract y * H⌋₊ := congrArg Fin.val e
  have hx := Nat.floor_le (mul_nonneg (Int.fract_nonneg x) (Nat.cast_nonneg (α:=ℝ) H))
  have hy := Nat.floor_le (mul_nonneg (Int.fract_nonneg y) (Nat.cast_nonneg (α:=ℝ) H))
  have hx' := Nat.lt_floor_add_one (Int.fract x * H)
  have hy' := Nat.lt_floor_add_one (Int.fract y * H)
  rw [he] at hx hx'
  rw [le_div_iff₀ (Nat.cast_pos.mpr hH),← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) H),
    ← abs_mul,abs_le]
  constructor <;> linarith

theorem dirichlet_boxes {ι : Type*} [Fintype ι] (f : ι → ℝ) (hH : 0 < H) :
    ∃ n : ℕ, 0 < n ∧ n ≤ H ^ Fintype.card ι ∧ ∀ i, ∃ k : ℤ,
      |n * f i - k| ≤ 1 / (H:ℝ) := by
  let B := H ^ Fintype.card ι
  let box (j : Fin (B+1)) (i : ι) := phaseBin hH (j.val * f i)
  have h : Fintype.card (ι → Fin H) < Fintype.card (Fin (B+1)) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨u,v,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt box h
  wlog hu : v.val < u.val generalizing u v
  · exact this v u hn.symm he.symm (by omega)
  refine ⟨u.val-v.val,Nat.sub_pos_of_lt hu,(Nat.sub_le _ _).trans (Nat.le_of_lt_succ u.isLt),?_⟩
  intro i
  refine ⟨⌊u.val * f i⌋ - ⌊v.val * f i⌋,?_⟩
  have hd := phaseBin_dist hH (x:=u.val*f i) (y:=v.val*f i) (congrFun he i)
  rw [Nat.cast_sub hu.le,Int.cast_sub]
  convert hd using 2
  rw [Int.fract,Int.fract]
  ring

theorem exp_return {k : ℤ} (h : |x/(2*π) - k| ≤ y) :
    ‖Complex.exp ((x:ℂ)*Complex.I) - 1‖ ≤ 2*π*y := by
  let d := x/(2*π)-k
  have he : (x:ℂ)*Complex.I = Complex.I*(↑(2*π*d):ℂ) + k * (2*(π:ℂ)*Complex.I) := by
    have ha : 2*π*d = x - k*(2*π) := by unfold d; field_simp
    rw [ha]
    push_cast
    ring
  rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < 2*π by positivity)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem simultaneous_return (hS : 0 < S) (z : ℝ) (hH : 0 < H) :
    ∃ t : ℝ, S ≤ t ∧ t ≤ S*(H:ℝ)^(primes z).card ∧
      ∀ p ∈ primes z, ‖arch t p-1‖ ≤ 2*π/H := by
  obtain ⟨n,hn,hb,he⟩ := dirichlet_boxes (fun p : ↥(primes z) => S * log (p.val:ℝ)/(2*π)) hH
  rw [Fintype.card_coe] at hb
  refine ⟨S*n,le_mul_of_one_le_right hS.le (by exact_mod_cast hn),
    mul_le_mul_of_nonneg_left (by exact_mod_cast hb) hS.le,?_⟩
  intro p hp
  obtain ⟨k,hk⟩ := he ⟨p,hp⟩
  rw [arch,← mul_one_div (2*π) (H:ℝ)]
  apply exp_return (k:=k)
  convert hk using 2
  dsimp
  ring

end
end AffineElliott
end
