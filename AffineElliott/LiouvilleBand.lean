module

public import AffineElliott.CosineBand
public import AffineElliott.PrimeSums
public import AffineElliott.Separation
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville

/-! # Liouville repulsion from two applications of the prime estimate -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH ArithmeticFunction

variable {n p q : ℕ} {t D b A X : ℝ} {S : Finset ℕ}

def liou (n : ℕ) : ℂ := ArithmeticFunction.liouville n

theorem liou_prime (hp : p.Prime) : liou p = -1 := by
  simp [liou,liouville_apply hp.ne_zero,cardFactors_apply_prime hp]

theorem liou_mul (m n : ℕ) : liou (m*n) = liou m * liou n := by
  simp only [liou,liouville_apply_mul,Int.cast_mul]

theorem liou_unit (hn : 0 < n) : ‖liou n‖ = 1 := by
  simp [liou,liouville_apply hn.ne',norm_pow]

theorem liou_phase : Phase liou :=
  ⟨⟨by simp [liou,liouville_apply_one],fun _ h => (liou_unit h).le,fun m n _ _ => liou_mul m n⟩,
    fun _ h => liou_unit h⟩

theorem liou_charge (hp : p.Prime) (g : ℕ → ℂ) :
    charge liou g p = (1+(g p).re) / p := by
  simp [charge,liou_prime hp]

def principalFlag (χ : DirichletCharacter ℂ q) : ℝ := if χ = 1 then 1 else 0

theorem flag_range (χ : DirichletCharacter ℂ q) :
    0 ≤ principalFlag χ ∧ principalFlag χ ≤ 1 := by
  unfold principalFlag
  split <;> simp

def primeError (A X D : ℝ) := 144012 * (2*A+7)^3 * √D * (log X)^3

theorem band_liou_lower (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 0 ≤ A) (hx : 2 ≤ X) (hd : 2 ≤ D) (hd' : D ≤ X^2) (hb : D ≤ b) (hb' : b ≤ 2*D)
    (hs : IntervalPoints D b S) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : (q:ℝ) ≤ X^A) (ht : |t| ≤ X^A) :
    bandPrimitive D (principalFlag χ) t b - bandPrimitive D (principalFlag χ) t D ≤
      b * (∑ p ∈ S with p.Prime, charge liou (twist χ t) p) + 2 * primeError A X D := by
  have h₁ := prime_sums hGRH hA hx hd hd' le_rfl hb hb' hs χ hq ht
  have h₂ := prime_sums hGRH hA hx hd hd' le_rfl hb hb' hs
    (1 : DirichletCharacter ℂ 1) (by simpa using one_le_rpow (by linarith : 1 ≤ X) hA)
    (show |(0:ℝ)| ≤ X^A by simp; positivity)
  have e (p : ℕ) : (1 : DirichletCharacter ℂ 1) p = 1 := by
    rw [Subsingleton.elim (p:ZMod 1) 1,map_one]
  let T := S.filter Nat.Prime
  let J (t : ℝ) := ∫ x in D..b, primeDensity t x
  have h₃ : ‖J 0 - T.card‖ ≤ primeError A X D := by
    rw [norm_sub_rev]
    simpa [T,J,primeError,primeDensity,powerPhase,e] using h₂
  have h₄ : ‖(principalFlag χ:ℂ)*J t - (∑ p ∈ T, twist χ t p)‖ ≤ primeError A X D := by
    rw [norm_sub_rev]
    simp only [principalFlag,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]
    exact h₁
  have h₅ := (Complex.re_le_norm _).trans (norm_add_le _ _ |>.trans (add_le_add h₃ h₄))
  rw [sub_add_sub_comm,Complex.sub_re,Complex.add_re (T.card:ℂ),Complex.natCast_re,
    Complex.re_sum] at h₅
  have he : (T.card:ℝ) + ∑ p ∈ T, (twist χ t p).re ≤ b * ∑ p ∈ T, charge liou (twist χ t) p := by
    rw [← show ∑ _p ∈ T, (1:ℝ) = T.card by simp,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun p hp => ?_
    have pr := (mem_filter.mp hp).2
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hs.1 _ (mem_filter.mp hp).1).2
      (charge_nonneg liou_phase.1 (twist_disk χ t) pr))
    rw [liou_charge pr,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr pr.ne_zero)]
  apply (cosine_integral (by linarith : 1 < D) hb (flag_range χ).1 (flag_range χ).2 t).trans
  change (J 0 + (principalFlag χ:ℂ) * J t).re ≤ b * (∑ p ∈ T, charge liou (twist χ t) p) + _
  linarith

end
end AffineElliott
end
