module

public import AffineElliott.WaveEnergy
public import AffineElliott.NeighborPrime

/-! # The product of local means in the remaining prime band -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace RoughPair

variable {p : ℕ} {y Y L x : ℝ}

theorem exponential_discount (hu : x ≤ 1/2) :
    exp (-(x+2*x^2)) ≤ 1-x := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have hf := mul_le_mul_of_nonneg_right (add_one_le_exp (x+2*x^2))
    (show 0 ≤ 1-x by linarith)
  nlinarith only [hf,mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]

theorem prime_discount (hp : p.Prime) (hl : 16 ≤ (p:ℝ)) (t : ℝ) :
    exp (-(2 * ((1-(arch t p).re) / (p:ℝ)) + 132 / (p:ℝ)^2)) ≤ ‖pairFactor p t‖ := by
  have hx : 0 < (p:ℝ) := by linarith
  have hb := (abs_le.mp ((Complex.abs_re_le_norm (arch t p)).trans_eq
    ((arch_phase _).2 _ hp.pos))).1
  have h : primeLoss p t ≤ 8/(p:ℝ) := by
    unfold primeLoss
    field_simp
    nlinarith
  have hd := primeLoss_nonneg hp t
  have h₁ : primeLoss p t ≤ 1/2 := h.trans ((div_le_iff₀ hx).mpr (by linarith))
  have h₂ := pow_le_pow_left₀ hd h 2
  rw [div_pow] at h₂
  refine le_trans ?_ ((exponential_discount h₁).trans (by linarith only [prime_loss hp t]))
  apply exp_le_exp.mpr
  unfold primeLoss
  unfold primeLoss at h₂
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₂]

theorem band_product (hL : 16 ≤ L) (Y t : ℝ) :
    exp (-(2 * cost (primes Y \ primes L) t + 132 / (⌊L⌋₊:ℝ))) ≤
      ‖∏ p ∈ primes Y \ primes L, pairFactor p t‖ := by
  have hN : 0 < ⌊L⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hb (p : ℕ) (hp : p ∈ primes Y \ primes L) : p.Prime ∧ L < p := by
    obtain ⟨hp,h⟩ := mem_sdiff.mp hp
    have h₁ := (mem_filter.mp hp).2
    exact ⟨h₁,lt_of_not_ge fun e => h ((primes_mem (by linarith : 0 ≤ L)).mpr ⟨h₁,e⟩)⟩
  have ht := square_reciprocal_tail (P:=primes Y \ primes L) hN fun p hp =>
    Nat.floor_lt (by linarith : 0 ≤ L) |>.mpr (hb p hp).2
  rw [norm_prod]
  have hi (p) (hp : p ∈ primes Y \ primes L) := prime_discount
    (hb p hp).1 (hL.trans (hb p hp).2.le) t
  apply le_trans _ (prod_le_prod₀ (fun _ _ => (exp_pos _).le) hi)
  rw [← exp_sum,exp_le_exp,sum_neg_distrib,sum_add_distrib,← mul_sum,cost]
  simp_rw [show ∀ p : ℕ, 132 / (p:ℝ)^2 = 132 * (1/(p:ℝ)^2) from fun p => by ring]
  rw [← mul_sum]
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

theorem wave_antitone (hy : y ≤ Y) (t : ℝ) :
    ‖waveProduct stepSlope stepShift Y (opposite t)‖ ≤
      ‖waveProduct stepSlope stepShift y (opposite t)‖ := by
  unfold waveProduct
  rw [← prod_sdiff (primes_mono hy),norm_mul,norm_prod]
  refine mul_le_of_le_one_left (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _) ?_)
  intro p hp
  have h := (mem_filter.mp (mem_sdiff.mp hp).1).2
  exact finiteMean_bound step_forms one_pos h.pos (Weight.unit 1)
    (fun i => valuation_based _ ((arch_phase _).2 _ h.pos))

end RoughPair

end
end AffineElliott
end
