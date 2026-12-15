/- Modified for complex arrays and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.Mellin.Finite
public import Chowla.Mellin.Prime
public import Chowla.Mellin.Scales
public import Chowla.PeriodicTwists.Bound
public import Chowla.PeriodicTwists.Second
public import Chowla.Mellin.Controls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Uniform Archimedean estimate for the two marked prime bands

The preceding finite Mellin analysis gives a sum of maximal subinterval
norms, with a common polynomial-height Archimedean twist and a separately
chosen periodic multiplier on each interval.

* `Mellin.Nodes` gives an exact partition of unity by equally spaced
  Fejér kernels, with the corresponding coefficient energy identity.
* `Mellin.Localization` labels each node by a value of the interval test.
  Only sites within distance `16*Q^2` of a boundary and the kernel tails
  contribute to the smoothing error.
* `Mellin.Products` extends the coefficients outside the target windows
  by truncating only the cofactor, preserving an exact factorization on
  the finite grid.
* `Mellin.GridEstimate` eliminates the prime phases by Cauchy–Schwarz.
  The squared kernel is summable. `Mellin.Cofactor` uses the array
  hypothesis at every grid frequency, with the full ordered divisor.
-/

@[expose] public noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

open PrimeTwist Levels.Band MarkedArithmetic PeriodicTwists Filter

/-- Archimedean estimate with all character and period costs included. -/
theorem eventually_target (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (ι : Type*) (C B : ℝ) (hC : 0 ≤ C) (j k : ℕ) :
    ∀ᶠ d in Ladder.arrays, @Target d.sig ι d.x C B (Terminal.rate d.x k) j := by
  filter_upwards [eventual_control C B j k, Ladder.base_large.eventually
    (prime_bound hGRH 3 (by norm_num))] with d h hprime
  let _ : Signal := d.sig
  let X := d.x
  obtain ⟨A,h⟩ := h
  have hX : 2 ≤ X := h.base
  intro S P D Q H K τ hS hT hDQ hd hQ hQ' hlog hb hK hKP hKU hτ I J w hw
  have hX₁ : 1 ≤ X := by linarith
  have hq := hT.ppos.trans hT.ple
  have hq₀ := zero_lt_one.trans_le hq
  have hq' := hQ'.trans (Real.rpow_le_self_of_one_le hX₁ (by norm_num))
  have hU := Terminal.rate_ge_one h.rad k
  have hu := zero_lt_one.trans_le hU
  have hU₁₄ := h.power.trans hQ
  have hUQ : Terminal.rate X k ^ 2 ≤ Q :=
    (pow_le_pow_right₀ hU (by decide : 2 ≤ 14)).trans hU₁₄
  have hU' : Terminal.rate X k ≤ Terminal.rate X k^2 := by nlinarith
  have hKQ := hKU.trans (hU'.trans hUQ)
  have hL := h.room Q hq hlog
  have hr : Real.log (2*Q) ≤ A * Ladder.R X := by
    have h₀ := Real.log_nonneg (show 1 ≤ 2*Q by linarith)
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) h₀]
  have ha (q : ℕ) (hq' : 0 < q) (hq'' : (q:ℝ) ≤ 2*Q) : Real.log q ≤ A * Ladder.R X :=
    (Real.log_le_log (by positivity) hq'').trans hr
  have actT : Acts (dyadicPrimes Q) := fun p hp => h.tests.acts p (hT.prime p hp)
    (ha p (hT.prime p hp).pos (hT.span p hp).2.le)
  have actS : Acts S := fun p hp => h.tests.acts p (hS.prime p hp)
    (ha p (hS.prime p hp).pos ((hS.span p hp).2.le.trans (by linarith)))
  obtain ⟨hH,hb'⟩ := budget_lower hS.hpos hb
  have hS' : LargePrimes S K :=
    fun p hp => ⟨hS.prime p hp, hKP.trans_le (hS.ple.trans (hS.span p hp).1)⟩
  have hT' : LargePrimes (dyadicPrimes Q) K :=
    fun p hp => ⟨hT.prime p hp, hKP.trans_le (hT.ple.trans (hT.span p hp).1)⟩
  have actK : ∀ g : ℕ, 0 < g → (g:ℝ) ≤ K → Dilates g :=
    fun g hg hg' => h.tests.dilates g hg (ha g hg (hg'.trans (by linarith)))
  refine periodic_bound actK hS' hT' hK hq₀.le (by positivity :
    0 ≤ 10^20 / Terminal.rate X k) w hw ?_
  intro g hg hg'
  let Y := X / g / Q
  have hyx : Q*Y = X/g := mul_div_cancel₀ _ hq₀.ne'
  obtain ⟨hY₀,hY'⟩ := cofactor_scale hX₁ hq hQ' hg
    (hg'.trans (hKU.trans (hU'.trans hUQ)))
  have hY : 1 ≤ Y := (Real.one_le_rpow hX₁ (by norm_num : (0:ℝ) ≤ 1/2)).trans hY₀
  let m := ⌈Y⌉₊
  have hm : Y ≤ (m:ℝ) := Nat.le_ceil _
  have hm' : (m:ℝ) ≤ 2*Y := by
    dsimp only [m]
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hY)]
  have hν := second_nu hS hY hb'
  have hw' := second_joint hS hT hd hDQ (one_le_mul_of_one_le_of_one_le hq hY) hb
  rw [← hyx]
  intro I' J' win hs q _ hχ χ
  have hχ' := ha q (NeZero.pos _) (hχ.trans (by linarith))
  refine windowed_character actT hS hT hd hY hU hUQ hm hm' χ hν hw' ?_ ?_ win hs
  · intro i hi z hz
    have hh := hprime hT (pow_pos hu 2) (hH.trans hU')
      (by rw [← pow_mul]; exact hU₁₄) hQ hq'
      (q:=1) (by simpa using Real.one_le_rpow hX₁ (by norm_num : (0:ℝ) ≤ 3)) 1 _
      (grid_difference hX hY' hm' hi hz)
    rwa [← pow_mul,show 2*2 = 4 by rfl] at hh
  intro z hz
  exact cofactor_bound h.tests h.depth (by linarith) h.logs hS hDQ actS hg
    (hg'.trans hKQ) hL h.width χ hχ' ((grid_height hX hC hτ hY' hm' hz).trans h.height)

end Chowla.Mellin
