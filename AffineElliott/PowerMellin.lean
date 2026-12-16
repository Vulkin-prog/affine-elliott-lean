module

public import AffineElliott.PowerBudget

/-! # Power savings for arbitrary periodic weights and a common twist -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Mellin Chowla.Ladder Chowla.Terminal
open Chowla.MarkedArithmetic Chowla.PrimeTwist Chowla.LogWeight
open ErdosGRH
variable {X Z : ℕ → ℝ} {σ : ℕ → Signal} {c α E : ℝ}
open Chowla.Levels.Band Chowla.PeriodicTwists Chowla.PrimeTwist.Spectrum
set_option linter.concreteInstances false

structure Budget [σ₀ : Signal] (X C B U : ℝ) (j A : ℕ) : Prop where
  tests : TestsAt A X
  base : 2 ≤ X
  one : 1 ≤ U
  saving : PowerTest X U A
  height : X^(C+3) ≤ X^A
  width : A*R X ≤ log X
  power : U^14 ≤ (log X)^44
  room : ∀ Q : ℝ, 1 ≤ Q → log Q ≤ B * R X →
    ((j:ℝ)+2)*log (2*Q) + 8 ≤ A*R X

theorem budget (hs : ArrayControl X σ) (ht : TwistSavings X σ c) (hc : 4*α < c)
    (hα : 0 < α) (hα' : α ≤ 1) (C B : ℝ) (j : ℕ) :
    ∀ᶠ i in atTop, ∃ A, @Budget (σ i) (X i) C B (power (X i) α) j A := by
  let A := max 1 (max ⌈C+3⌉₊ ⌈((j:ℝ)+2)*(B+1)+8⌉₊)
  have h₁ : C+3 ≤ (A:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (le_trans (le_max_left ..) (le_max_right ..)))
  have h₂ : ((j:ℝ)+2)*(B+1)+8 ≤ (A:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (le_trans (le_max_right ..) (le_max_right ..)))

  filter_upwards [(tendsto_arrays hs).eventually (tests_eventually A),
    hs.1.eventually_ge_atTop 2,(R_tendsto.comp hs.1).eventually_ge_atTop 1,
    hs.1.eventually (log_room A),power_test hs.1 ht hc A,
    ((power_large hα).comp hs.1).eventually_ge_atTop 1] with i htest hx hr he hp hu
  let _ : Signal := σ i
  change 1 ≤ R (X i) at hr
  have hx₁ : 1 < X i := by linarith
  refine ⟨A,htest,hx,hu,hp,?_,he,?_,?_⟩
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx₁.le h₁
  · have hl : 1 ≤ log (X i) := by
      unfold R at hr
      linarith [log_le_sub_one_of_pos (log_pos hx₁)]
    rw [power_eq hx₁]
    exact (pow_le_pow_left₀ (by positivity) (rpow_le_self_of_one_le hl hα') 14).trans
      (pow_le_pow_right₀ hl (by decide))
  intro Q hQ hq
  rw [log_mul (by norm_num) (by linarith)]
  have hh : log 2 + log Q ≤ (B+1)*R (X i) := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ R (X i)),
    mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (j:ℝ)+2)]

/-- No geometric input is needed for the estimate on disjoint intervals. -/
theorem mellin (hGRH : DirichletLNonvanishingRightOfHalf) (ι : Type*)
    (hs : ArrayControl X σ) (ht : TwistSavings X σ c) (hc : 4*α < c)
    (hα : 0 < α) (hα' : α ≤ 1) (B : ℝ) {C : ℝ} (hC : 0 ≤ C) (j : ℕ) :
    ∀ᶠ i in atTop, @Target (σ i) ι (X i) C B (power (X i) α) j := by
  filter_upwards [budget hs ht hc hα hα' C B j,hs.1.eventually
    (Chowla.Mellin.prime_bound hGRH 3 (by norm_num))] with i h hprime
  let _ : Signal := σ i
  let U := power (X i) α
  let X := X i
  obtain ⟨A,h⟩ := h
  have hX : 2 ≤ X := h.base
  intro S P D Q H K τ hS hT hDQ hd hQ hQ' hlog hb hK hKP hKU hτ I J w hw
  have hX₁ : 1 ≤ X := by linarith
  have hq := hT.ppos.trans hT.ple
  have hq₀ := zero_lt_one.trans_le hq
  have hq' := hQ'.trans (Real.rpow_le_self_of_one_le hX₁ (by norm_num))
  have hU := h.one
  have hu := zero_lt_one.trans_le hU
  have hU₁₄ := h.power.trans hQ
  have hUQ : U ^ 2 ≤ Q :=
    (pow_le_pow_right₀ hU (by decide : 2 ≤ 14)).trans hU₁₄
  have hU' : U ≤ U^2 := by nlinarith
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
    0 ≤ 10^20 / U) w hw ?_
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
  exact cofactor_power hu h.saving (by linarith) hS hDQ actS hg
    (hg'.trans hKQ) hL h.width χ hχ' ((grid_height hX hC hτ hY' hm' hz).trans h.height)

end LastBlock

end
end AffineElliott
end
