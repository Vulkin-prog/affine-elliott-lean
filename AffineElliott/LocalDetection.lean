module

public import AffineElliott.ExceptionalPrimes
public import AffineElliott.WeakInverse

/-! # A second application of the inverse theorem at the conductor scale -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {δ A : ℝ}

theorem log_box_small (A : ℝ) (d : ℕ) :
    ∀ᶠ X : ℝ in atTop, ((log X)^A)^d < X := by
  let r := A*(d:ℝ)
  have h := (isLittleO_log_rpow_rpow_atTop r (by norm_num : (0:ℝ) < 1)).def
    (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [h,eventually_gt_atTop 0,tendsto_log_atTop.eventually_gt_atTop 0] with X he hx hl
  change ‖log X ^ r‖ ≤ 1/2*‖X^(1:ℝ)‖ at he
  rw [rpow_one,norm_of_nonneg hx.le] at he
  rw [← rpow_mul_natCast hl.le]
  exact ((Real.le_norm_self _).trans he).trans_lt (by linarith)

theorem character_forces_small (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 1 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∀ Q : ℕ, 0 < Q → (Q:ℝ) ≤ X → ∀ f : ℕ → ℂ, Phase f →
    HasFit f X X A (1/32) → ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X →
    ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → CharacterAway Q χ f →
    (q:ℝ) ≤ (log X)^A := by
  filter_upwards [polynomial_separation hGRH hA (show (0:ℝ)<1 by norm_num),
    exceptional_cost (show (0:ℝ)<1/64 by norm_num),eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop 1] with X hs he hx hl
  rintro Q hQ hQ' f hf ⟨b,hb,hb',ψ,_,t,ht,hd⟩ q hq hq' χ hχ h
  let _ : NeZero b := ⟨hb.ne'⟩
  have hx₀ := zero_lt_one.trans_le hx
  have hb'' : (b:ℝ) ≤ X^A := hb'.trans
    (rpow_le_rpow (zero_le_one.trans hl) (log_le_self hx₀.le) (by linarith))
  have h₁ : distSq f (twist χ 0) X ≤ 1/32*log (log X) := by
    linarith only [exceptional_distance hQ hf h X,he Q hQ hQ']
  have ha := hs X (by rw [rpow_one,exp_log hx₀]) le_rfl f f hf.1 hf.1 (fun _ _ => rfl)
    q b (hq'.trans (self_le_rpow_of_one_le hx hA)) hb'' χ ψ 0 t (by rw [abs_zero]; positivity)
    ht (by linarith)
  obtain ⟨e,_⟩ := ha.1.descend hχ
  exact (Nat.cast_le.mpr (Nat.le_of_dvd hb e)).trans hb'

/-- At a scale polynomially bounded by a growing conductor, even arbitrary
phase changes on the prime factors of Q cannot support a large correlation.
It suffices that one site comes from a primitive character of that conductor. -/
theorem local_detection (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hδ : 0 < δ) (d : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ (I : Finset ℕ), InScale X I →
    ∀ f : Fin k → ℕ → ℂ, (∀ j, Phase (f j)) → ∀ w : ℕ → ℂ, Weight M w →
    ∀ Q : ℕ, 0 < Q → (Q:ℝ) ≤ X → ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X → X ≤ (q:ℝ)^d →
    ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ j, CharacterAway Q χ (f j) →
    ‖joint a b (fun j => positivePart (f j)) w I‖ < δ*X := by
  obtain ⟨A,hA,hw⟩ := weak_phase_inverse hGRH ha hM (by norm_num : (0:ℝ)<1) hδ
    (by norm_num : (0:ℝ)<1/32)
  filter_upwards [hw,log_box_small A d,character_forces_small hGRH hA,
    eventually_gt_atTop 0] with X hv hs hc hx
  intro I hI f hf w hper Q hQ hQ' q hq hq' hpow χ hχ j he
  by_contra! hl
  let s (l : Fin k) : PhaseSite := ⟨X,f l,f l,hf l,(hf l).1.2.1⟩
  have e : (fun l => (s l).value) = (fun l => positivePart (f l)) :=
    funext fun l => unmarked (hf l).1.disk _
  have hu : ∀ l, (s l).admissible X 1 := by
    intro l
    exact ⟨by rw [rpow_one,exp_log hx],le_rfl⟩
  have hi : HasFit (f j) X X A (1/32) :=
    hv ⟨s,hu,I,hI,w,hper,by rwa [e]⟩ j
  have hn := hc Q hQ hQ' (f j) (hf j) hi q hq' χ hχ he
  exact hs.not_ge (hpow.trans (pow_le_pow_left₀ (Nat.cast_nonneg q) hn _))

end
end AffineElliott
end
