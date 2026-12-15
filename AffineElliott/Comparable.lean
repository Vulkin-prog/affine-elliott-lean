module

public import AffineElliott.KataiCube

/-! # Comparable intervals and simultaneous coverage of all admissible preimages -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


def scaledWindow (c C X : ℝ) := Icc ⌈c*X⌉₊ ⌊C*X⌋₊

def windowGowers (d : ℕ) (f : ℕ → ℂ) (c C X : ℝ) :=
  blockGowers d f ⌈c*X⌉₊ (#(scaledWindow c C X))

variable {c C X : ℝ} {n : ℕ}

theorem mem_scaledWindow (h : 0 ≤ C*X) :
    n ∈ scaledWindow c C X ↔ c*X ≤ (n:ℝ) ∧ (n:ℝ) ≤ C*X := by
  rw [scaledWindow,mem_Icc,Nat.ceil_le,Nat.le_floor_iff h]

theorem scaledWindow_eq (c C X : ℝ) :
    scaledWindow c C X = Ico ⌈c*X⌉₊ (⌈c*X⌉₊ + #(scaledWindow c C X)) := by
  ext m
  rw [scaledWindow,mem_Icc,mem_Ico,Nat.card_Icc]
  omega

theorem window_card_bounds (hc : 0 < c) (hC : c < C) :
    ∀ᶠ X in atTop, (C-c)*X/2 ≤ (#(scaledWindow c C X):ℝ) ∧
      (#(scaledWindow c C X):ℝ) ≤ C*X ∧ 0 < #(scaledWindow c C X) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (4/(C-c))]
    with X hx hl
  have hh := (div_le_iff₀' (sub_pos.mpr hC)).mp hl
  have hc' : 0 < C := hc.trans hC
  have hl' := Nat.ceil_lt_add_one (show 0 ≤ c*X by positivity)
  have hr := Nat.lt_floor_add_one (C*X)
  have he : (⌈c*X⌉₊:ℝ) ≤ ⌊C*X⌋₊ := by linarith
  have he' := Nat.cast_le.mp he
  have hl'' := Nat.le_ceil (c*X)
  have hr' := Nat.floor_le (show 0 ≤ C*X by positivity)
  have ht : (1:ℝ) ≤ ⌈c*X⌉₊ := by
    exact_mod_cast Nat.ceil_pos.mpr (mul_pos hc hx)
  rw [scaledWindow,Nat.card_Icc,Nat.cast_sub (by omega)]
  push_cast
  exact ⟨by linarith,by linarith,by omega⟩

theorem window_top (hc : 0 < c) (hC : c < C) :
    Tendsto (fun X => #(scaledWindow c C X)) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [window_card_bounds hc hC,eventually_ge_atTop (2*n/(C-c):ℝ)]
    with X hh hl
  exact Nat.cast_le.mp (le_trans (by linarith [(div_le_iff₀' (sub_pos.mpr hC)).mp hl]) hh.1)

namespace Katai
variable {a p : ℕ} {b : ℤ}

theorem maps_all (ha : 0 < a) (b : ℤ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, c*X ≤ (n:ℝ) → (n:ℝ) ≤ 2*X →
      lin a b n ∈ Ioc 0 (prefixFactor a * dyadSize X) := by
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_gt_atTop (-(b:ℝ)/c),
    eventually_ge_atTop (b:ℝ)] with X hx hl hu n hn hn'
  have h : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have he : 0 < (a:ℝ)*n + b := by
    linarith [(div_lt_iff₀' hc).mp hl,le_mul_of_one_le_left (Nat.cast_nonneg n) h]
  have hz : (lin a b n:ℝ) = (a:ℝ)*n + b := by
    have h' : 0 < (a:ℤ)*n + b := by exact_mod_cast he
    unfold lin
    exact_mod_cast Int.toNat_of_nonneg h'.le
  rw [mem_Ioc,← Nat.cast_pos (α:=ℝ),← Nat.cast_le (α:=ℝ),hz,Nat.cast_mul,prefixFactor]
  push_cast
  have hh := dyadSize_lower hx
  exact ⟨he,by nlinarith [mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg a),
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg a)]⟩

def left (A : Finset ℕ) : ℝ := 1 / (2*(((A.sup id:ℕ):ℝ)+8))

theorem left_bounds (A : Finset ℕ) : 0 < left A ∧ left A < 1/4 := by
  unfold left
  exact ⟨by positivity,one_div_lt_one_div_of_lt (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) (A.sup id)])⟩

theorem cover_all {A : Finset ℕ} (hA : ∀ p ∈ A, 12 < p) (a : ℕ) (b : ℤ) :
    ∀ᶠ X : ℝ in atTop, ∀ p ∈ A, covers a b p (closedDyad X) (scaledWindow (left A) (1/4) X) := by
  refine (eventually_all_finset A).mpr fun p hp => ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (2*|(primeOffset a b p:ℝ)|)] with X hx he n hn x hh
  obtain ⟨hl,hu⟩ := (closedDyad_inScale hx.le).2 n hn
  have h₁ : (12:ℝ) < p := by exact_mod_cast hA p hp
  have h₂ : (p:ℝ) ≤ ((A.sup id:ℕ):ℝ) := by exact_mod_cast (le_sup (f:=id) hp)
  have h₃ : (p:ℝ)*x + (primeOffset a b p:ℝ) = n := by exact_mod_cast hh
  have hh' := abs_le.mp (show |(primeOffset a b p:ℝ)| ≤ X/2 by linarith)
  have hpos : 0 < (x:ℝ) := pos_of_mul_pos_right (by linarith [hh'.2] :
    0 < (p:ℝ)*x) (Nat.cast_nonneg p)
  have hnn : 0 ≤ x := by exact_mod_cast hpos.le
  refine ⟨hnn,?_⟩
  rw [mem_scaledWindow (by positivity),← Int.cast_natCast,Int.toNat_of_nonneg hnn]
  constructor
  · rw [left,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h₂ hpos.le,hh'.2]
  · nlinarith [mul_le_mul_of_nonneg_right h₁.le hpos.le,hh'.1]

end Katai

end
end AffineElliott
end
