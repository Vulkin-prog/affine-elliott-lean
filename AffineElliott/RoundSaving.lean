module

public import AffineElliott.RoundData

/-! # Absorb rounding costs while retaining a fixed power -/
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

def exponent (δ : ℝ) := min δ 1 / 4
def threshold (j : ℕ) := stretch*(1+8*((j:ℝ)+1))

theorem exponent_pos (hd : 0 < δ) : 0 < exponent δ := by
  unfold exponent
  positivity

theorem effective (t : Room x z a B C) (w : RealParameters x z p q h S a b B C)
    (hd : 0 < δ) :
    (p^exponent δ)^2 ≤ (⌊p⌋₊:ℝ)^δ ∧ 4*(R z)^5/p ≤ 1/(p^exponent δ)^2 := by
  obtain ⟨hl,hp,_,hpf⟩ := left_band t w
  have hf : 2 ≤ (⌊p⌋₊:ℝ) := t.left.trans hl
  have hp' : 1 ≤ p := by linarith
  have hp₀ := zero_lt_one.trans_le hp'
  have h₁ : (p^exponent δ)^4 = p^(min δ 1) := by
    rw [←rpow_mul_natCast hp₀.le]
    congr 1
    unfold exponent
    push_cast
    ring
  have h₂ : (p^exponent δ)^2 * (p^exponent δ)^2 = p^(min δ 1) := by
    rw [←h₁]
    ring
  constructor
  · have h₃ : p ≤ (⌊p⌋₊:ℝ)^2 := by nlinarith
    have h₄ : (p^exponent δ)^2 * (p^exponent δ)^2 ≤ ((⌊p⌋₊:ℝ)^δ)^2 := by
      rw [h₂,←rpow_mul_natCast (by linarith : 0 ≤ (⌊p⌋₊:ℝ)),mul_comm, rpow_mul (y:=(↑(2:ℕ):ℝ))
        (by linarith : 0 ≤ (⌊p⌋₊:ℝ)),rpow_natCast]
      exact (rpow_le_rpow_of_exponent_le hp' (min_le_left δ 1)).trans (rpow_le_rpow hp₀.le h₃ hd.le)
    nlinarith [rpow_pos_of_pos (by linarith : 0 < (⌊p⌋₊:ℝ)) δ]
  · have hx : 0 < log x := by linarith [t.outer]
    have hv : (4*(R z)^5)^2 ≤ p := by
      refine (pow_le_pow_left₀ (by have := t.large; positivity) t.five 2).trans ?_
      rw [←rpow_mul_natCast hx.le,show a/2*(↑(2:ℕ):ℝ) = a by push_cast;ring]
      exact w.lowerP
    have hu : (p^exponent δ)^2 * (p^exponent δ)^2 ≤ p := by
      rw [h₂]
      exact (rpow_le_rpow_of_exponent_le hp' (min_le_right δ 1)).trans_eq (rpow_one _)
    rw [div_le_div_iff₀ hp₀ (by positivity)]
    nlinarith [sq_nonneg (4*(R z)^5-(p^exponent δ)^2)]

theorem absorb {T U A : ℝ} (ht : 0 < T) (h : threshold j ≤ T)
    (hu : T^2 ≤ U) (ha : A ≤ 1/T^2) :
    stretch*(1/U+4*(2*((j:ℝ)+1)*A)) ≤ 1/T := by
  have h₁ := one_div_le_one_div_of_le (pow_pos ht 2) hu
  have h₂ := stretch_pos
  calc
    _ ≤ stretch*(1/T^2+4*(2*((j:ℝ)+1)*(1/T^2))) := by gcongr
    _ = threshold j / T^2 := by unfold threshold;ring
    _ ≤ T/T^2 := div_le_div_of_nonneg_right h (sq_nonneg _)
    _ = _ := by field_simp

theorem rounded (t : Room x z a B C) (w : RealParameters x z p q h S a b B C)
    (hd : 0 < δ) (hb : 1000000 ≤ b) (hB : b ≤ B)
    (ht : exp 1 ≤ p^exponent δ) (hl : threshold j ≤ p^exponent δ)
    (σ : Signal)
    (hw : MalcevRow x z σ (a/2) b (B+1) (C+stretch) j k m δ) :
    sliding σ z S (band q) j k m h (p^exponent δ) ≤ 1/p^exponent δ := by
  obtain ⟨V,hV,hh,h₁,h₂,h₃,hm⟩ := data t w hb hB
  obtain ⟨hu,ha⟩ := effective t w hd
  have ht' := (exp_pos _).trans_le ht
  have he := (le_self_pow₀ ((one_le_exp_iff.mpr zero_le_one).trans ht)
    (by decide : (2:ℕ) ≠ 0)).trans hu
  let D : Terminal.Scene := ⟨σ,z,⌊p⌋₊,⌈q⌉₊,length h,V,j⟩
  exact (sliding_le D S (band q) k m t.base.le hh h₁ h₂ h₃ ht he (hm j)
    (hw _ _ _ _ hV)).trans (absorb ht' hl hu ha)

end Rounding
end LastBlock

end
end AffineElliott
end
