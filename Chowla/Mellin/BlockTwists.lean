module

public import Chowla.Mellin.Dilation
public import Chowla.Mellin.Factors
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Removing a prescribed divisor and both sharp endpoints

The chosen unit scalar can depend on the whole product, including all
its repeated prime factors. -/
set_option linter.concreteInstances false

@[expose] public noncomputable section
open Finset
namespace Chowla.Mellin
variable [σ₀ : Signal] {Y U : ℝ} {q d : ℕ}

/-- Twisted array at one height. -/
def twisted (χ : DirichletCharacter ℂ q) (s : ℝ) (n : ℕ) : ℂ :=
  signalAt n * χ n * (n:ℂ)^((s:ℂ)*Complex.I)

theorem multiples_block (χ : DirichletCharacter ℂ q) (s : ℝ) (hd : 0 < d)
    (act : Dilates d) (hY : 0 < Y) :
    ‖∑ n ∈ block Y 4 with d ∣ n, twisted χ s n‖ ≤
      ‖∑ n ∈ block (Y/d) 4, twisted χ s n‖ := by
  obtain ⟨w,hw,ha⟩ := act
  let b := w * χ d * (d:ℂ)^((s:ℂ)*Complex.I)
  have hd' : 0 < (d:ℝ) := by positivity
  have hb : ‖b‖ ≤ 1 := by
    unfold b
    rw [norm_mul,norm_mul,hw,one_mul,
      ← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hd']
    simpa using χ.norm_le_one d
  refine le_trans ?_ (mul_le_of_le_one_left (norm_nonneg _) hb)
  rw [← norm_mul, mul_sum]
  apply le_of_eq
  congr 1
  symm
  have he (n : ℕ) : n ∈ block (Y/d) 4 ↔ d*n ∈ block Y 4 := by
    rw [mem_block (by positivity), mem_block (by positivity), Nat.cast_mul,
      div_right_comm, ← mul_div_assoc,div_le_iff₀ hd',le_div_iff₀ hd',mul_comm _ (d:ℝ)]
  refine sum_bij (fun n _ => d*n) (fun n hn => mem_filter.mpr ⟨(he _).mp hn,
    dvd_mul_right _ _⟩) (fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hd) ?_ ?_
  · intro n hn
    obtain ⟨hn',hdn⟩ := mem_filter.mp hn
    exact ⟨_, (he (n/d)).mpr ((Nat.mul_div_cancel' hdn).symm ▸ hn'), Nat.mul_div_cancel' hdn⟩
  intro n _
  have hp := Complex.ofReal_mul_cpow (Nat.cast_nonneg (α := ℝ) d) (n:ℂ) ((s:ℂ)*Complex.I)
  simp only [Complex.ofReal_natCast] at hp
  simp only [twisted,b,ha,Nat.cast_mul,map_mul,hp]
  ring

omit σ₀ in
theorem block_of_prefix (f : ℕ → ℂ) (hY : 8 ≤ Y) (hu : 0 < U)
    (h : ∀ y : ℝ, Y/8 ≤ y → y ≤ 4*Y →
      ‖∑ n ∈ Ioc 0 ⌊y⌋₊, f n‖ * U ≤ y) :
    ‖∑ n ∈ block Y 4, f n‖ ≤ 8*Y / U := by
  have hy : 0 < Y := by linarith
  let a := ⌈Y/4⌉₊ - 1
  have ha : a + 1 = ⌈Y/4⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.mpr (by positivity))
  have hh : (a:ℝ) + 1 = (⌈Y/4⌉₊:ℝ) := by exact_mod_cast ha
  have hl : Y/8 ≤ a := by linarith [Nat.le_ceil (Y/4)]
  have hr : (a:ℝ) ≤ 4*Y := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Y/4)]
  have hab := Nat.le_floor hr
  have he : (∑ n ∈ block Y 4, f n) =
      (∑ n ∈ Ioc 0 ⌊4*Y⌋₊, f n) - ∑ n ∈ Ioc 0 a, f n := by
    rw [block, ← ha, show Icc (a+1) ⌊4*Y⌋₊ = Ioc a ⌊4*Y⌋₊ by
      ext n; simp, ← sum_Ioc_consecutive f (Nat.zero_le a) hab]
    abel
  have ha' := h a hl hr
  rw [Nat.floor_natCast] at ha'
  rw [he, le_div_iff₀ hu]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) hu.le).trans ?_
  linarith [h (4*Y) (by linarith) le_rfl]

end Chowla.Mellin
