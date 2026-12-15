module

public import AffineElliott.BlockCycle
public import AffineElliott.LocalDetection

/-! # Bounding conductors without a finite-field character sum estimate -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M Q q : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {δ : ℝ}
    {w : ℕ → ℂ} {F : Fin k → ℕ → ℂ}

theorem stable_block_compare (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ j, StableAt Q (F j)) (J L : ℕ) :
    ‖blockAverage a b M Q J w F - blockAverage a b M Q L w F‖ ≤
      capCost a b J + capCost a b L := by
  let N := capPeriod M Q (max J L) * formSize a b
  have hN : formSize a b ≤ N := Nat.le_mul_of_pos_left _ (capPeriod_pos hM hQ _)
  have h₁ := stable_block_sample ha hM hQ hw hF J hN
    ((capPeriod_dvd (le_max_left _ L) M Q).trans (dvd_mul_right _ _))
  have h₂ := stable_block_sample ha hM hQ hw hF L hN
    ((capPeriod_dvd (le_max_right J _) M Q).trans (dvd_mul_right _ _))
  rw [norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)

theorem block_compare (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ j, BasedOn Q (F j)) (J L : ℕ) :
    ‖blockAverage a b M Q J w F - blockAverage a b M Q L w F‖ ≤
      capCost a b J + capCost a b L :=
  stable_block_compare ha hM hQ hw (fun i => (hF i).stableAt) J L

/-- Use any fixed sufficiently deep cap, then sample at exactly its period.
Here the correlation at the new scale is an ordinary phase correlation. -/
theorem block_at_cap (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hδ : 0 < δ) (d J : ℕ) :
    ∀ᶠ q : ℕ in atTop, 0 < q ∧ ∀ Q : ℕ, q ≤ Q → Q ≤ q^d →
    ∀ w : ℕ → ℂ, Weight M w → ∀ F : Fin k → ℕ → ℂ, (∀ i, BasedOn Q (F i)) →
    ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ j, CharacterAway Q χ (F j) →
    ‖blockAverage a b M Q J w F‖ ≤ capCost a b J + δ := by
  let e := d*(J+4)
  obtain ⟨x₀,h₀⟩ := eventually_atTop.mp (local_detection hGRH ha hM hδ e)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop M,eventually_ge_atTop (formSize a b),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop x₀] with q hq hm hs hx
  refine ⟨hq,?_⟩
  intro Q he hQ' w hw F hF χ hχ j hj
  let _ : NeZero q := ⟨hq.ne'⟩
  have hQ := hq.trans_le he
  let N := capPeriod M Q J
  have hN : Q ≤ N := capPeriod_large hM hQ _
  have hq' := he.trans hN
  have hN' := hq.trans_le hq'
  have hu : N ≤ q^e := by
    calc
      _ ≤ Q * Q^(J+3) := Nat.mul_le_mul_right _ (hm.trans he)
      _ = Q^(J+4) := (pow_succ' Q (J+3)).symm
      _ ≤ (q^d)^(J+4) := Nat.pow_le_pow_left hQ' _
      _ = _ := (pow_mul _ _ _).symm
  have hi := h₀ (N:ℝ) (hx.trans (Nat.cast_le.mpr hq')) _ (natural_scale N) F
    (fun i => (hF i).1) w hw Q hQ (Nat.cast_le.mpr hN) q (Nat.cast_le.mpr hq')
    (by exact_mod_cast hu) χ hχ j hj
  have hd : ‖dyadicAverage a b N w F‖ ≤ δ := by
    rw [dyadicAverage,norm_div,Complex.norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr hN')]
    exact hi.le
  exact (norm_le_norm_sub_add _ _).trans (add_le_add
    (block_sample ha hM hQ hw hF J (hs.trans hq') (dvd_refl N)) hd)

/-- Uniform in the truncation once the minimum precision and the minimum
conductor have been fixed. The support Q may contain unrelated primes. -/
theorem block_vanish (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hδ : 0 < δ) (d : ℕ) :
    ∃ L T : ℕ, ∀ J : ℕ, L ≤ J → ∀ q : ℕ, T ≤ q → ∀ Q : ℕ, q ≤ Q → Q ≤ q^d →
    ∀ w : ℕ → ℂ, Weight M w → ∀ F : Fin k → ℕ → ℂ, (∀ i, BasedOn Q (F i)) →
    ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ j, CharacterAway Q χ (F j) →
    ‖blockAverage a b M Q J w F‖ ≤ δ := by
  have h := show 0 < δ/4 by positivity
  obtain ⟨L,hL⟩ := eventually_atTop.mp (capCost_small a b h)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (block_at_cap hGRH ha hM h d L)
  refine ⟨L,T,?_⟩
  intro J hJ q hq Q he hQ w hw F hF χ hχ j hj
  obtain ⟨hq',ht⟩ := hT q hq
  have h₁ := ht Q he hQ w hw F hF χ hχ j hj
  have h₂ := block_compare ha hM (hq'.trans_le he) hw hF J L
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₂ h₁).trans ?_)
  linarith [hL J hJ,hL L le_rfl]

end
end AffineElliott
end
