module

public import AffineElliott.RoundBand
public import AffineElliott.Windows

/-! # Real band starts and the cost of enlarging the final block -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Ladder Chowla.Levels.Band
open Chowla.Law (mem_primes)
variable {x z p q h a b B C E δ η : ℝ} {S : Finset ℕ} {k m j : ℕ}

structure RealParameters (x z p q h : ℝ) (S : Finset ℕ) (a b B C : ℝ) : Prop where
  lowerP : (log x)^a ≤ p
  upperP : p ≤ (log z)^2
  lowerQ : (log z)^b ≤ q
  upperQ : q ≤ (log x)^B
  length : q^20 ≤ h
  upper : h ≤ exp (C*(R z)^2)
  primes : S ⊆ Rounding.band p
  massP : 1/(R z)^5 ≤ mass S

namespace Rounding

def stretch : ℝ := 2^21
def length (h : ℝ) := ⌈(2:ℝ)^20*h⌉₊

theorem stretch_pos : 0 < stretch := by unfold stretch; positivity

theorem length_bounds (hq : 1 ≤ q) (hh : q^20 ≤ h) :
    0 < h ∧ h ≤ length h ∧ (length h:ℝ) ≤ stretch*h ∧ ⌈q⌉₊^20 ≤ length h := by
  have hh' := (one_le_pow₀ hq (n:=20)).trans hh
  have hu : (⌈q⌉₊:ℝ) ≤ 2*q := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hq)]
  have hl : 2^20*h ≤ (length h:ℝ) := Nat.le_ceil _
  refine ⟨zero_lt_one.trans_le hh',by linarith,?_,?_⟩
  · unfold length stretch
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (2:ℝ)^20*h from mul_nonneg (by norm_num) (zero_le_one.trans hh'))]
  · have ht : (⌈q⌉₊:ℝ)^20 ≤ length h := calc
      _ ≤ (2*q)^20 := pow_le_pow_left₀ (Nat.cast_nonneg _) hu _
      _ = (2:ℝ)^20*q^20 := mul_pow _ _ _
      _ ≤ (2:ℝ)^20*h := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ ≤ _ := hl
    exact_mod_cast ht

theorem length_max (hz : 1 ≤ R z) (hh : h ≤ exp (C*(R z)^2))
    (hu : (length h:ℝ) ≤ stretch*h) :
    (length h:ℝ) ≤ exp ((C+stretch)*(R z)^2) := by
  have hp := stretch_pos
  have hle := le_mul_of_one_le_right hp.le (one_le_pow₀ hz (n:=2))
  rw [add_comm C,add_mul,exp_add]
  exact hu.trans (mul_le_mul (hle.trans (by linarith [add_one_le_exp (stretch*(R z)^2)]))
    hh (nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans hu) hp)
    (exp_pos _).le)

theorem separate (hz : 2 ≤ log z) (hb : 1000000 ≤ b)
    (hp : p ≤ (log z)^2) (hq : (log z)^b ≤ q) : 2*p ≤ q := by
  have hz' : 1 ≤ log z := by linarith
  calc
    _ ≤ log z * (log z)^2 := by
      exact (mul_le_mul_of_nonneg_left hp (by norm_num)).trans
        (mul_le_mul_of_nonneg_right hz (sq_nonneg _))
    _ = (log z)^(3:ℝ) := by rw [rpow_ofNat];ring
    _ ≤ _ := (rpow_le_rpow_of_exponent_le hz' (by linarith : (3:ℝ) ≤ b)).trans hq

theorem band_disjoint (hs : S ⊆ band p) (h : 2*p ≤ q) : Disjoint S (band q) := by
  rw [disjoint_left]
  intro n hn hn'
  exact (mem_band.mp (hs hn)).1.2.not_ge (h.trans (mem_band.mp hn').1.1)

theorem rounded_disjoint (hp : 0 ≤ p) (hs : S ⊆ Law.primes ⌊p⌋₊) (h : 2*p ≤ q) :
    Disjoint S (Law.primes ⌈q⌉₊) := by
  rw [disjoint_left]
  intro n hn hn'
  have hle : 2*⌊p⌋₊ ≤ ⌈q⌉₊ := by
    exact_mod_cast (show 2*(⌊p⌋₊:ℝ) ≤ ⌈q⌉₊ by linarith [Nat.floor_le hp,Nat.le_ceil q])
  exact (mem_primes.mp (hs hn)).1.2.not_ge (hle.trans (mem_primes.mp hn').1.1)

end Rounding
end LastBlock

end
end AffineElliott
end
