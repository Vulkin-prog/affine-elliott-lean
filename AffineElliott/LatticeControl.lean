module

public import AffineElliott.ShortShifts

/-! # A weighted generalized von Neumann inequality on lattice patches -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open OAI.Erdos3 Chowla.LinearForms
variable {ι J : Type} [Fintype ι] [Fintype J] {q H : ℕ} {B x : ℝ}
    {u w : ι → ℤ} {v d : J → ι → ℤ} {g : J → ℤ → ℂ} {f : (ι → ℤ) → ℂ}
variable {X : ℕ → ℝ} {M : ℕ} {U : ℕ → (ι → ℤ) → ℂ} {F : ℕ → (ι → ZMod M) → (ι → ℝ) → ℂ}
    {δ C ρ : ℝ} {P : Patch}

theorem cancel_length {R G : ℝ} (d : ℕ) (hx : 0 < x) (hC : 1 ≤ C)
    (hρ : 0 < ρ) (hH : ρ*x ≤ (H:ℝ)) (hq : (q:ℝ) ≤ C*x) (hG : 0 ≤ G)
    (h : H * R ≤ (H:ℝ) * δ + (q:ℝ)^d*q*G/x^d) :
    R ≤ δ + (C^d*C/ρ)*G := by
  have h₀ := zero_le_one.trans hC
  have he : (q:ℝ)^d*q*G/x^d ≤ (H:ℝ) * (C^d*C/ρ*G) := by
    calc
      _ ≤ (C*x)^d*(C*x)*G/x^d := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hq _)
          hq (Nat.cast_nonneg _) (by positivity)) hG) (by positivity)
      _ = (ρ*x)*(C^d*C/ρ*G) := by rw [mul_pow]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hH (by positivity)
  have hh := h.trans (add_le_add le_rfl he)
  rw [← mul_add] at hh
  exact le_of_mul_le_mul_left hh ((mul_pos hρ hx).trans_le hH)

def mixed (f : (ι → ℤ) → ℂ) (v : J → ι → ℤ) (g : J → ℤ → ℂ) (p : ι → ℤ) :=
  f p * ∏ j, g j (v j ⬝ᵥ p)

theorem line_control (hX : Tendsto X atTop atTop) (hM : 0 < M) (ht : Test X U F)
    (hu : u ≠ 0) (hv : ∀ j, Separates u (v j))
    (hp : ∀ᶠ i in atTop, OnPatch P u (X i) (U i)) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ i in atTop, ∀ b : ℕ → ℂ, (∀ m, ‖b m‖ ≤ 2) →
      ∀ g : J → ℤ → ℂ, (∀ j z, ‖g j z‖ ≤ 1) →
      ‖latticeMean (X i) (fun p => U i p * (b (index P (u ⬝ᵥ p)) * ∏ j, g j (v j ⬝ᵥ p)))‖ ≤
        δ + A * globalGowers (Fintype.card J+2) b (X i) := by
  obtain ⟨B,_,hc⟩ := ht.compact
  obtain ⟨w,hw,hm⟩ := period_direction hu hM
  choose d hd hz using hv
  obtain ⟨C,hC,hq⟩ := field_room P u w v d B
  obtain ⟨ρ,hρ,hs⟩ := ht.short hX hm hδ
  have hC' := zero_lt_one.trans_le hC
  refine ⟨C^Fintype.card ι*C/ρ,by positivity,?_⟩
  filter_upwards [ht.disk,hc,hp,hs,hX.eventually_ge_atTop 4]
    with i h₀ hi hi' h₁ hx b hb g hg
  have hx' : 1 ≤ X i := by linarith
  obtain ⟨q,hq',hq'',hr⟩ := hq (X i) hx'
  let _ : Fact q.Prime := ⟨hq'⟩
  obtain ⟨H,hH,hH',hshift⟩ := h₁
  have hn : H ≤ q := Nat.cast_le (α:=ℝ) |>.mp
    (hH'.trans (le_trans (by linarith) hr.dyad.le))
  have hqw := small_nonzero hw hr.first
  have hqd (j) := small_nonzero (hd j) (hr.shifts j)
  let D := fun p : ι → ℤ =>
    liftBlock q (X i) b (slopeMod P q * (reduce q u ⬝ᵥ reduce q p) + shiftMod P q (X i)) *
      liftedProduct q v g (reduce q p)
  have hD (p) : ‖D p‖ ≤ 2 := by
    rw [show D p = _ from rfl,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (prod_unit_bound
      (fun j _ => hg j _))).trans (liftBlock_bound _ _ hb _)
  have he := hshift D hD
  have heq : (fun p => U i p * D p) =
      fun p => U i p * (b (index P (u ⬝ᵥ p)) * ∏ j, g j (v j ⬝ᵥ p)) :=
    funext (hr.lift hx hi.1 hi' b g)
  rw [heq] at he
  apply cancel_length (Fintype.card ι) (zero_lt_one.trans_le hx') hC hρ hH hq''
    (blockGowers_nonneg _ _ _ _)
  apply he.trans
  apply add_le_add le_rfl
  apply (lattice_line_sum _ (shiftMod P q (X i)) hr.slope_ne hqw hqd hz
    (zero_lt_one.trans_le hx') hi.1 hr.box h₀ hg (liftBlock q (X i) b) hn).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (liftBlock_gowers hx' hr.dyad b (Fintype.card J+1)) (by positivity)) (by positivity)

end Directions

end
end AffineElliott
end
