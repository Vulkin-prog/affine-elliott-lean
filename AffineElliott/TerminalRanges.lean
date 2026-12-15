module

public import AffineElliott.TerminalScale
public import Chowla.Ladder.Marked
public import Chowla.Sieve.PrimeCount

/-! # Converting the terminal parameters to the hypotheses of descent -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Ladder
open Chowla.Levels.Band (mass)
variable {X Z : ℕ → ℝ} {a b B C E : ℝ} {P Q h : ℕ} {S : Finset ℕ}

/-- The outer logarithm and the terminal logarithm remain distinct. -/
structure Parameters (x z : ℝ) (P Q h : ℕ) (S : Finset ℕ) (a b B C : ℝ) : Prop where
  lowerP : (log x)^a ≤ P
  upperP : (P:ℝ) ≤ (log z)^2
  lowerQ : (log z)^b ≤ Q
  upperQ : (Q:ℝ) ≤ (log x)^B
  length : Q^20 ≤ h
  upper : (h:ℝ) ≤ exp (C*(R z)^2)
  primes : S ⊆ Chowla.Law.primes P
  massP : 1/(R z)^5 ≤ mass S

theorem outer_mass {r : ℝ} (hr : 1 ≤ r) (hr' : 16*B ≤ r)
    (hQ : 2 ≤ Q) (hu : log Q ≤ B*r)
    (hc : (Q:ℝ) ≤ 8 * log Q * (Chowla.Law.primes Q).card) :
    1/r^5 ≤ mass (Chowla.Law.primes Q) := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hr₀ := zero_lt_one.trans_le hr
  have he : 16 * log Q ≤ r^5 := by
    apply le_trans _ (pow_le_pow_right₀ hr (by decide : 2 ≤ 5))
    linarith [mul_le_mul_of_nonneg_right hr' hr₀.le]
  calc
    _ ≤ ∑ _ ∈ Chowla.Law.primes Q, 1/(2*(Q:ℝ)) := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity)
        (by positivity)]
      linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) (Chowla.Law.primes Q).card)]
    _ ≤ _ := sum_le_sum fun p hp => by
      have hh := Chowla.Law.mem_primes.mp hp
      exact one_div_le_one_div_of_le (by exact_mod_cast hh.2.pos)
        (by exact_mod_cast hh.1.2.le)

theorem to_window (hx : Tendsto X atTop atTop) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (C : ℝ) :
    ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
      TerminalWindow (Z i) P Q h S (a/2) b (2*B) C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp Chowla.Sieve.eventually_prime_count
  have hZ := hn.large hx
  have hb' : 0 < b := by linarith
  have hB' : 0 < B := hb'.trans_le hB
  have hp := (tendsto_rpow_atTop ha).comp (tendsto_log_atTop.comp hx)
  have hq := (tendsto_rpow_atTop hb').comp (tendsto_log_atTop.comp hZ)
  filter_upwards [hn,hn.logs hx,hx.eventually_gt_atTop 1,
    (R_tendsto.comp hZ).eventually_ge_atTop 1,
    (R_tendsto.comp hZ).eventually_ge_atTop (16*(2*B)),
    hp.eventually_ge_atTop 2,hq.eventually_ge_atTop 2,
    hq.eventually_ge_atTop N] with i hi he hx' hr hr' hp' hq' hn'
  intro P Q h S w
  have hP : 2 ≤ P := by exact_mod_cast hp'.trans w.lowerP
  have hQ : 2 ≤ Q := by exact_mod_cast hq'.trans w.lowerQ
  have hQA : N ≤ Q := by exact_mod_cast hn'.trans w.lowerQ
  have h₁ := log_pos hi.1
  have h₂ := log_pos hx'
  have h₃ : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have h₄ : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have h₅ : log Q ≤ 2*B*R (Z i) := by
    apply (log_le_log h₄ w.upperQ).trans
    rw [log_rpow h₂]
    change B*R (X i) ≤ _
    linarith [mul_le_mul_of_nonneg_left he.2.2.1 hB'.le]
  refine ⟨hi.1,hr,hP,hQ,?_,?_,?_,h₅,w.length,?_,w.primes,w.massP,
    outer_mass hr hr' hQ h₅ (hN Q hQA)⟩
  · apply le_trans _ (log_le_log (by positivity) w.lowerP)
    rw [log_rpow h₂]
    change _ ≤ a * R (X i)
    linarith [mul_le_mul_of_nonneg_left he.2.2.2 ha.le]
  · simpa [R,log_pow] using log_le_log h₃ w.upperP
  · simpa [R,log_rpow h₁] using log_le_log (by positivity) w.lowerQ
  · have hu : 0 < (h:ℝ) := by exact_mod_cast (pow_pos (show 0 < Q by omega) 20).trans_le w.length
    exact (log_le_iff_le_exp hu).mpr w.upper

end LastBlock

end
end AffineElliott
end
