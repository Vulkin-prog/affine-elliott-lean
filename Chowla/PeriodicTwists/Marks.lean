/- Modified for complex arrays and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.PeriodicTwists.Classes
public import Chowla.Mellin.Dilation
public import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The effect of dividing by a small common divisor

The marks on the prime bands are unchanged. Both the signal
and the imaginary power change by unit scalars. -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
set_option linter.concreteInstances false

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.PeriodicTwists
variable [σ₀ : Chowla.Signal]
open Mellin Levels.Band

variable {S T : Finset ℕ} {g : ℕ} {K : ℝ}

def LargePrimes (S : Finset ℕ) (K : ℝ) : Prop :=
  ∀ p ∈ S, p.Prime ∧ K < p

omit σ₀ in
theorem LargePrimes.coprime (h : LargePrimes S K) (hg : 0 < g) (hg' : (g:ℝ) ≤ K)
    {p : ℕ} (hp : p ∈ S) : Nat.Coprime p g := by
  obtain ⟨hprime,hgt⟩ := h p hp
  have hpg : g < p := by exact_mod_cast hg'.trans_lt hgt
  exact hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hg hpg)

omit σ₀ in
theorem LargePrimes.mark_eq (h : LargePrimes S K) (hg : 0 < g) (hg' : (g:ℝ) ≤ K)
    (n : ℕ) : mark S (g*n) = mark S n := by
  unfold mark
  congr 1
  refine sum_congr rfl fun p hp => ?_
  simp only [(h.coprime hg hg' hp).dvd_mul_left]

omit σ₀ in
theorem LargePrimes.nu_eq (h : LargePrimes S K) (hg : 0 < g) (hg' : (g:ℝ) ≤ K)
    (j n : ℕ) : ν S j (g*n) = ν S j n := by
  unfold ν Levels.Band.count
  congr 1
  refine sum_congr rfl fun v _ => ?_
  have hc : Nat.Coprime (∏ i, (v i : ℕ)) g :=
    Nat.Coprime.prod_left fun i _ => h.coprime hg hg' (v i).property
  simp only [hc.dvd_mul_left]

def wave (S T : Finset ℕ) (j : ℕ) (τ : ℝ) (n : ℕ) : ℂ :=
  tagged S T j n * (n:ℂ)^((τ:ℂ)*Complex.I)

private def factor (w : ℂ) (g : ℕ) (τ : ℝ) : ℂ := w * (g:ℂ)^((τ:ℂ)*Complex.I)

omit σ₀ in
private theorem factor_norm {w : ℂ} (hw : ‖w‖ = 1) (hg : 0 < g) (τ : ℝ) :
    ‖factor w g τ‖ = 1 := by
  have hg' : (0:ℝ) < g := Nat.cast_pos.mpr hg
  rw [factor,norm_mul,hw,one_mul,
    ← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hg']
  simp

private theorem wave_mul {w : ℂ} (he : ∀ n, signalAt (g*n) = w * signalAt n)
    (hS : LargePrimes S K) (hT : LargePrimes T K) (hg : 0 < g)
    (hg' : (g:ℝ) ≤ K) (j : ℕ) (τ : ℝ) (n : ℕ) :
    wave S T j τ (g*n) = factor w g τ * wave S T j τ n := by
  have hp := Complex.ofReal_mul_cpow (Nat.cast_nonneg (α := ℝ) g) (n:ℂ) ((τ:ℂ)*Complex.I)
  simp only [Complex.ofReal_natCast] at hp
  simp only [wave, factor, tagged, he, hS.nu_eq hg hg', hT.mark_eq hg hg',
    Nat.cast_mul, hp]
  ring

theorem residue_wave_norm (act : Dilates g) (hS : LargePrimes S K) (hT : LargePrimes T K) (hg : 0 < g)
    (hg' : (g:ℝ) ≤ K) (D : Finset ℕ) (m r j : ℕ) (τ : ℝ) :
    ‖residueSum D (g*m) (g*r) (wave S T j τ)‖ =
      ‖residueSum (scaled g D) m r (wave S T j τ)‖ := by
  obtain ⟨w,hw,he⟩ := act
  rw [residue_scale D hg]
  have he : residueSum (scaled g D) m r (fun n => wave S T j τ (g*n)) =
      factor w g τ * residueSum (scaled g D) m r (wave S T j τ) := by
    simp only [residueSum,mul_sum,mul_ite,mul_zero,wave_mul he hS hT hg hg']
  rw [he,norm_mul,factor_norm hw hg,one_mul]

end Chowla.PeriodicTwists
