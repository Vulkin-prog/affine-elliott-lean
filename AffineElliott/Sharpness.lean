module

public import AffineElliott.PureBlocks

/-! # Sharpness at every system of distinct affine roots -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH

variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}

/-- Uniform in the site, the height and the character, without primitivity. -/
def HeightObstruction (X B : ℝ) (D : ℕ) (t : Fin k → ℝ) :=
  ∀ j : Fin k, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X^D →
    ∀ (χ : DirichletCharacter ℂ q) (s : ℝ), 2*|s| ≤ |t j| →
      B < distSq (arch (t j)) (twist χ s) X

theorem small_slope (v : Fin k → ℝ) (d : ℕ) :
    ∃ η : ℝ, 0 < η ∧ slopeCost v d * (2*η) ≤ 1/2 := by
  have hs := slopeCost_nonneg v d
  refine ⟨1/(4*(slopeCost v d+1)),by positivity,?_⟩
  field_simp
  linarith

/-- Sharpness in Theorem 7.2. The constants work at every length.
The choice of η precedes even the distance threshold B. -/
theorem local_sharp (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (d : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ B : ℝ, ∀ᶠ X : ℝ in atTop,
      ∀ H : ℕ, 0 < H → H ≤ dyadSize X →
      let t := sharpTwists (beta a b) η (localHeight k (d+1) X H)
      (∀ j, (pureSites X t j).admissible X 1) ∧
      localFrequency (beta a b) t X H (d+1) = η ∧
      HeightObstruction X B (k+d+1) t ∧
      (∀ u, Ico u (u+H) ⊆ closedDyad X →
        ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧
          (H:ℝ)/2 ≤ ‖∑ n ∈ Ico u (u+H), polyTwist (pureRow a b X t) p n‖) ∧
      ∀ C : ℝ, 0 ≤ C → X/12 ≤ maxTotal X H C (blockGowers (d+1) (pureRow a b X t)) := by
  obtain ⟨η,hη,hc⟩ := small_slope (beta a b) d
  refine ⟨η,hη,fun B => ?_⟩
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop (formSize a b:ℝ),
    eventually_ge_atTop (2*shiftRadius (beta a b)),
    sharp_separation hGRH ha.2.2 hη (show 0 < (1/2:ℝ)^(d+1) by positivity)
      (k-1+(d+1)) B] with X hx hf hr hsep
  intro H hh hH t
  have hx₀ : 0 < X := by linarith
  have hx₁ : 1 ≤ X := by linarith
  have hb : (H:ℝ) ≤ 2*X := le_trans (Nat.cast_le.mpr hH) (closedDyad_card hx₁)
  have hbox := localHeight_box k (d+1) hx₁ hh hb
  have hfreq : localFrequency (beta a b) t X H (d+1) = η :=
    sharp_frequency ha.1 ha.2.2 hη.le hx₀ hh _
  have hc' : slopeCost (beta a b) d * η ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (show η ≤ 2*η by linarith) (slopeCost_nonneg _ _)).trans hc
  have large := fun u (hu : Ico u (u+H) ⊆ closedDyad X) =>
    pure_block ha hf hr hh hu hfreq.le hc'
  refine ⟨pure_admissible hx₀ t,hfreq,?_,large,?_⟩
  · have hk := ha.1
    rw [show k+d+1 = k-1+(d+1)+1 by omega]
    exact fun j => hsep j _ hbox.1 hbox.2
  intro C hC
  refine local_lower hx hh hH hC (fun u m _ =>
    blockGowers_le_one d _ _ fun n _ => markedRow_bound (weight_one 1) _ _ n) ?_
  intro u hu
  obtain ⟨p,hp,hl⟩ := large u hu
  have h := hl.trans (polyTwist_block u hh hp)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 3*H by positivity)
  linarith

/-- The global construction in §5. Even the unweighted sum itself is
large. The same proof covers k = 1. -/
theorem global_sharp (hGRH : DirichletLNonvanishingRightOfHalf) (ha : Forms a b) :
    ∃ η : ℝ, 0 < η ∧ ∀ B : ℝ, ∀ᶠ X : ℝ in atTop,
      let t := sharpTwists (beta a b) η (X^(k-1))
      (∀ j, (pureSites X t j).admissible X 1) ∧
      momentSize (beta a b) t X = η ∧ HeightObstruction X B k t ∧
      X/4 ≤ ‖∑ n ∈ closedDyad X, pureRow a b X t n‖ := by
  obtain ⟨η,hη,hc⟩ := small_slope (beta a b) 0
  refine ⟨η,hη,fun B => ?_⟩
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop (formSize a b:ℝ),
    eventually_ge_atTop (2*shiftRadius (beta a b)),
    sharp_separation hGRH ha.2.2 hη zero_lt_one (k-1) B] with X hx hf hr hsep
  intro t
  have hx₀ : 0 < X := by linarith
  have hx₁ : 1 ≤ X := by linarith
  have hsize : momentSize (beta a b) t X = η := by
    rw [show t = _ from rfl,sharp_size ha.1 ha.2.2 hη.le (by positivity)]
    field_simp
  refine ⟨pure_admissible hx₀ t,hsize,?_,?_⟩
  · have h := fun j => hsep j _ (one_le_pow₀ hx₁) le_rfl
    rw [Nat.sub_add_cancel ha.1] at h
    exact h
  have hfreq : localFrequency (beta a b) t X (dyadSize X) (0+1) ≤ 2*η := by
    rw [localFrequency,hsize,pow_one,mul_comm]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hx₀).mpr (closedDyad_card hx₁)) hη.le
  have hi : Ico ⌈X⌉₊ (⌈X⌉₊+dyadSize X) ⊆ closedDyad X := (closedDyad_eq hx).symm.subset
  obtain ⟨p,hp,hl⟩ := pure_block ha hf hr (dyadSize_pos hx) hi hfreq hc
  rw [← closedDyad_eq hx,Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)] at hl
  simp only [polyTwist,Polynomial.eval_C,← sum_mul,norm_mul,turn_norm,mul_one] at hl
  linarith [dyadSize_lower hx]

end
end AffineElliott
end
