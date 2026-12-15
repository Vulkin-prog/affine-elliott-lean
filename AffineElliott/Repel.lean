module

public import AffineElliott.Agreement
public import Chowla.PrimeTwist.Expansion

/-! # Repulsion of different twists on a dyadic prime band -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla.PrimeTwist
open ErdosGRH

theorem dyadic_count_grows (hGRH : DirichletLNonvanishingRightOfHalf) :
    Tendsto (fun Q => ((dyadicPrimes Q).card:ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr fun A => ?_
  filter_upwards [eventually_dyadic_lower hGRH,eventually_ge_atTop 2,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (16*A)] with Q hQ h hA
  have h₀ : 0 < Q := by linarith
  have h₁ := log_pos (show 1 < Q by linarith)
  have h₂ := sqrt_pos_of_pos h₀
  have e := log_pow (√Q) 2
  rw [sq_sqrt h₀.le,Nat.cast_ofNat] at e
  have hl : log Q ≤ 2*√Q := by linarith [log_le_self h₂.le]
  have hk : √Q / 2 ≤ Q / log Q := by
    rw [div_le_div_iff₀ (by norm_num) h₁]
    nlinarith [sq_sqrt h₀.le,mul_le_mul_of_nonneg_left hl h₂.le]
  linarith

theorem dyadic_small_error : ∀ᶠ n : ℝ in atTop, 576000 * n ^ ((2:ℝ)/3) ≤ n/4 := by
  filter_upwards [eventually_ge_atTop ((576000*4:ℝ)^3)] with n hn
  have hn' : 0 ≤ n := (by norm_num : (0:ℝ) ≤ (576000*4:ℝ)^3).trans hn
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
  apply (pow_le_pow_iff_left₀ (by positivity) hn' (by decide : 3 ≠ (0:ℕ))).mp
  rw [mul_pow,mul_pow,← rpow_mul_natCast hn',show (2:ℝ)/3 * (↑(3:ℕ):ℝ) = 2 by norm_num,rpow_two]
  linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg n)]

theorem dyadic_small (hGRH : DirichletLNonvanishingRightOfHalf) {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℝ, (log X)^44 ≤ D → D ≤ X →
    ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X^A → ∀ (χ : DirichletCharacter ℂ q) (u : ℝ),
    |u| ≤ X^A → (χ ≠ 1 ∨ 400 ≤ |u|) →
    ‖∑ p ∈ dyadicPrimes D, twist χ u p‖ ≤ ((dyadicPrimes D).card:ℝ)/2 := by
  have hg : Tendsto (fun X => log X ^ 44) atTop atTop :=
    (tendsto_pow_atTop (by decide : 44 ≠ 0)).comp tendsto_log_atTop
  obtain ⟨D₀,hD⟩ := eventually_atTop.mp ((dyadic_count_grows hGRH).eventually dyadic_small_error)
  filter_upwards [eventually_norm_twisted_prime_expansion hGRH A hA,
    hg.eventually_ge_atTop D₀] with X h e
  intro D hd hl q hq hq' χ u hu hex
  have he := hD D (e.trans hd)
  have h₀ : 0 ≤ ((dyadicPrimes D).card:ℝ) := by positivity
  apply (h D hd hl q hq' χ u hu).trans
  split
  · rename_i hχ
    have ht := hex.resolve_left (not_not.mpr hχ)
    have ht' : 96 * ((dyadicPrimes D).card:ℝ)/(1+|u|) ≤ ((dyadicPrimes D).card:ℝ)/4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  linarith

def charge (f g : ℕ → ℂ) (p : ℕ) : ℝ := (1-(f p * conj (g p)).re) / p

theorem charge_nonneg {f g : ℕ → ℂ} (hf : CompleteDisk f) (hg : CompleteDisk g)
    {p : ℕ} (hp : p.Prime) : 0 ≤ charge f g p := by
  refine div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans ?_)) (by positivity)
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hg.2.1 p hp.pos)).trans (hf.2.1 p hp.pos)

/-- Unweighted cancellation on a dyadic prime interval suffices. Bounding
the denominator above and below saves a partial summation. -/
theorem dyadic_repulsion {D : ℝ} (hD : 0 < D) {f g : ℕ → ℂ} (hf : CompleteDisk f)
    (hg : CompleteDisk g) (h : ‖∑ p ∈ dyadicPrimes D, f p * conj (g p)‖ ≤
    ((dyadicPrimes D).card:ℝ)/2) :
    ∑ p ∈ dyadicPrimes D, 1/(p:ℝ) ≤ 4 * ∑ p ∈ dyadicPrimes D, charge f g p := by
  have e := (Complex.re_le_norm _).trans h
  rw [Complex.re_sum] at e
  have u : D * ∑ p ∈ dyadicPrimes D, 1/(p:ℝ) ≤ ((dyadicPrimes D).card:ℝ) := by
    rw [mul_sum]
    apply (sum_le_card_nsmul _ _ 1 ?_).trans (by simp)
    intro p hp
    have l := (mem_dyadicPrimes.mp hp).1
    rw [← mul_div_assoc,mul_one]
    exact (div_le_one (hD.trans_le l)).mpr l
  have v : ∑ p ∈ dyadicPrimes D, (1-(f p * conj (g p)).re) ≤
      2*D * ∑ p ∈ dyadicPrimes D, charge f g p := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨l,r,pr⟩ := mem_dyadicPrimes.mp hp
    have h₀ := (hD.trans_le l).ne'
    exact le_trans (le_of_eq (show 1-(f p * conj (g p)).re = (p:ℝ) * charge f g p by
      rw [charge,mul_div_cancel₀ _ h₀])) (mul_le_mul_of_nonneg_right r.le (charge_nonneg hf hg pr))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at v
  apply le_of_mul_le_mul_left _ hD
  linarith

end
end AffineElliott
end
