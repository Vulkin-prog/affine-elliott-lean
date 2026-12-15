module

public import AffineElliott.SilentAverage

/-! # A cancellation criterion using finite sets of short translations -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
variable {ι σ : Type} [Fintype ι] {M q s : ℕ} {X : ℕ → ℝ} {x δ η : ℝ}
    {U V : ℕ → (ι → ℤ) → ℂ} {F : ℕ → (ι → ZMod q) → (ι → ℝ) → ℂ}

theorem sum_shifts_bound {u v : (ι → ℤ) → ℂ} {B : ℝ} (hx : 1 ≤ x)
    (hB : 0 ≤ B) (hc : Confined x B u) (hu : ∀ p, ‖u p‖ ≤ 1)
    (S : Finset σ) (t : σ → ι → ℤ) (hδ : 0 < δ)
    (hs : ∀ p, ‖∑ k ∈ S, v (p+t k)‖ ≤ S.card * δ) :
    ‖∑ k ∈ S, latticeMean x (fun p => u p * v (p+t k))‖ ≤
      (2*B+1)^Fintype.card ι * (S.card * δ) := by
  have hf := hc.finite (zero_lt_one.trans_le hx) hB
  rw [← latticeMean_sum x S (fun k p => u p * v (p+t k)) (fun k _ => hf.mul_left _)]
  simp_rw [← mul_sum]
  apply latticeMean_bound hx hB (hc.mul _) (by positivity)
  intro p
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hu p)).trans (hs p)

/-- The shifts may be chosen after fixing the accuracy. -/
theorem Test.cancel (ht : Test X U F) (hX : Tendsto X atTop atTop)
    (hv : ∀ᶠ i in atTop, ∀ n, ‖V i n‖ ≤ 1)
    (h : ∀ η δ : ℝ, 0 < η → 0 < δ → ∀ᶠ i in atTop, ∃ S : Finset σ, S.Nonempty ∧
      ∃ t : σ → ι → ℤ, (∀ k ∈ S, ‖scaled (X i) (t k)‖ ≤ η ∧ reduce q (t k) = 0) ∧
        ∀ n, ‖∑ k ∈ S, V i (n+t k)‖ ≤ S.card * δ) :
    Tendsto (avg X U V) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B,hB,hc⟩ := ht.compact
  let C := (2*B+1)^Fintype.card ι
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨η,hη,hh⟩ := ht.small_shift_two hX (by positivity : 0 < ε/3)
  let δ := (ε/3)/C
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hX.eventually_ge_atTop 1,hc,ht.disk,hv,hh,h η δ hη hδ]
    with i hx hc' hu hv' hi hs
  obtain ⟨S,hS,t,ht',hs'⟩ := hs
  have hS' : (0:ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  let L := avg X U V i
  let R := fun k => latticeMean (X i) (fun p => U i p * V i (p+t k))
  have he (k) (hk : k ∈ S) : ‖L-R k‖ ≤ ε/3 := by
    have h₁ := hi _ (ht' k hk).1 (ht' k hk).2 (fun p => V i (p+t k))
      (fun p => (hv' _).trans (by norm_num))
    unfold L avg
    rw [← latticeMean_shift (X i) (fun n => U i n * V i n) (t k)]
    exact h₁
  have hsum := (norm_sum_le _ _).trans (sum_le_sum he)
  rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hsum
  have h₁ := norm_le_norm_sub_add ((S.card:ℂ)*L) (∑ k ∈ S, R k)
  rw [norm_mul,Complex.norm_natCast] at h₁
  have h₂ : ‖∑ k ∈ S, R k‖ ≤ S.card * (ε/3) := by
    refine (sum_shifts_bound hx hB hc'.1 hu S t hδ hs').trans_eq ?_
    change C * (S.card * δ) = _
    unfold δ
    rw [mul_left_comm,mul_div_cancel₀ _ hC.ne']
  rw [dist_zero_right]
  change ‖L‖ < ε
  apply lt_of_mul_lt_mul_left _ hS'.le
  linarith [mul_pos hS' hε]

end Directions

end
end AffineElliott
end
