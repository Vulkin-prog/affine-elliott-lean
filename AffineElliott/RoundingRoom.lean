module

public import AffineElliott.RealRanges

/-! # Uniform room at the two logarithmic scales -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Ladder Chowla.Levels.Band
open Chowla.Law (mem_primes)
variable {x z p q h a b B C E δ η : ℝ} {S : Finset ℕ} {k m j : ℕ}

namespace Rounding
variable {N : ℕ}

structure Room (x z a B C : ℝ) : Prop where
  outer : 2 ≤ log x
  inner : 2 ≤ log z
  base : 1 < z
  left : 2 ≤ (log x)^(a/2)
  five : 4*(R z)^5 ≤ (log x)^(a/2)
  large : 1 ≤ R z
  ample : 16*(2*(B+1)) ≤ R z
  pair : R x ≤ 2*R z
  length : (C+stretch)*(R z)^2 ≤ log z
  primes : ∀ n : ℕ, (log x)^(a/2) ≤ n → (n:ℝ) ≤ 8*log n*(Law.primes n).card

theorem room {X Z : ℕ → ℝ} (hx : Tendsto X atTop atTop) (hn : Near X Z E) (ha : 0 < a)
    (B C : ℝ) : ∀ᶠ i in atTop, Room (X i) (Z i) a B C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp Chowla.Sieve.eventually_prime_count
  have hz := hn.large hx
  have h₁ := (tendsto_rpow_atTop (half_pos ha)).comp (tendsto_log_atTop.comp hx)
  filter_upwards [hn, hn.logs hx,(tendsto_log_atTop.comp hx).eventually_ge_atTop 2,
    (tendsto_log_atTop.comp hz).eventually_ge_atTop 2,h₁.eventually_ge_atTop 2,
    h₁.eventually_ge_atTop N, (R_tendsto.comp hz).eventually_ge_atTop 1,
    (R_tendsto.comp hz).eventually_ge_atTop (16*(2*(B+1))),
    hz.eventually (Terminal.length_room (C+stretch)),
    hx.eventually (AffineElliott.loglog_power 5 (half_pos ha) 128 (by norm_num))]
    with i hi hlogs hx' hz' h₂ h₃ h₄ h₅ h₆ h₇
  refine ⟨hx',hz',hi.1,h₂,?_,h₄,h₅,by linarith [hlogs.2.2.1],h₆,?_⟩
  · have h := pow_le_pow_left₀ (zero_le_one.trans h₄) hlogs.2.2.2 5
    change 128*(R (X i))^5 ≤ _ at h₇
    simp only [Function.comp_apply] at h
    linarith only [h,h₇]
  intro n h
  exact hN _ (by exact_mod_cast h₃.trans h)

variable (t : Room x z a B C) (w : RealParameters x z p q h S a b B C)
include t w

theorem left_band :
    (log x)^(a/2) ≤ ⌊p⌋₊ ∧ 4 ≤ p ∧ (⌊p⌋₊:ℝ) ≤ (log z)^2 ∧ p ≤ 2*(⌊p⌋₊:ℝ) := by
  have hx : 0 < log x := by linarith [t.outer]
  have hl := w.lowerP
  rw [←add_halves a,rpow_add hx] at hl
  have h₁ : 2*((log x)^(a/2)) ≤ p := (mul_le_mul_of_nonneg_right t.left
    (rpow_pos_of_pos hx _).le).trans hl
  have h₂ : 4 ≤ p := by linarith [t.left]
  have h₃ := Nat.lt_floor_add_one p
  exact ⟨by linarith [t.left],h₂,(Nat.floor_le (by linarith : 0 ≤ p)).trans w.upperP,
    by linarith⟩

theorem right_band (hb : 1000000 ≤ b) :
    (log z)^b ≤ ⌈q⌉₊ ∧ 2*p ≤ q ∧ (⌈q⌉₊:ℝ) ≤ (log x)^(B+1) := by
  have h₁ := separate t.inner hb w.upperP w.lowerQ
  have h₂ := (left_band t w).2.1
  have hu := Nat.ceil_lt_add_one (by linarith : 0 ≤ q)
  have hx := t.outer
  refine ⟨w.lowerQ.trans (Nat.le_ceil _),h₁,?_⟩
  rw [rpow_add_one (by linarith : log x ≠ 0)]
  exact (show (⌈q⌉₊:ℝ) ≤ q*2 by linarith).trans
    (mul_le_mul w.upperQ hx (by norm_num) (rpow_nonneg (by linarith) _))

theorem full_bands (hb : 1000000 ≤ b) (hB : b ≤ B) :
    1/(R z)^5 ≤ mass (Law.primes ⌊p⌋₊) ∧ 1/(R z)^5 ≤ mass (Law.primes ⌈q⌉₊) := by
  obtain ⟨hl,_,hu,_⟩ := left_band t w
  obtain ⟨_,hq,hq'⟩ := right_band t w hb
  have h₁ : 2 ≤ (⌊p⌋₊:ℝ) := t.left.trans hl
  have hp : (⌊p⌋₊:ℝ) ≤ p := Nat.floor_le (by linarith [(left_band t w).2.1])
  have hq₀ : (⌊p⌋₊:ℝ) ≤ ⌈q⌉₊ := by linarith [Nat.le_ceil q]
  constructor
  · apply outer_mass (B:=2) t.large (by linarith [t.ample]) (by exact_mod_cast h₁)
      _ (t.primes _ hl)
    simpa [R,log_pow] using log_le_log (show 0 < (⌊p⌋₊:ℝ) by linarith) hu
  apply outer_mass t.large t.ample (by exact_mod_cast h₁.trans hq₀) _ (t.primes _ (hl.trans hq₀))
  refine (log_le_log (by linarith : 0 < (⌈q⌉₊:ℝ)) hq').trans ?_
  rw [log_rpow (by linarith [t.outer])]
  change (B+1)*R x ≤ _
  nlinarith [mul_le_mul_of_nonneg_left t.pair (by linarith : 0 ≤ B+1)]

end Rounding
end LastBlock

end
end AffineElliott
end
