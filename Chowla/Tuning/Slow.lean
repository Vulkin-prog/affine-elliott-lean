module

public import Chowla.Tuning.Variation
public import Mathlib.Data.Nat.Find

/-! # Diagonal choice of a slowly varying multiplier

Only fixed prime identities are requested eventually. This keeps the
argument independent of any effective Diophantine approximation bound.
-/
@[expose] public noncomputable section
open Finset Filter
namespace Chowla.Tuning

private lemma log_eventually {A B ε : ℝ} (ha : 0 ≤ A) (hb : 0 < B) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, A * Real.log (B*X) ≤ ε * X := by
  have ht : Tendsto (fun X : ℝ => B*X) atTop atTop := tendsto_id.const_mul_atTop hb
  have hp : 0 < ε / ((A+1)*B) := by positivity
  filter_upwards [eventually_gt_atTop 0,
    ht.eventually (Real.isLittleO_log_id_atTop.def hp)] with X hx h
  change ‖Real.log (B*X)‖ ≤ _ * ‖B*X‖ at h
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ B*X)] at h
  have h' := (le_abs_self _).trans h
  refine (mul_le_mul_of_nonneg_left h' ha).trans ?_
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)).trans_eq ?_
  field_simp

/-- The requirement at a particular finite stage of the diagonal choice. -/
def Ready (z : ℕ → ℂ) (X : ℝ) (m : ℕ) (w : ℕ → ℂ) : Prop :=
  (∀ n, ‖w n‖ = 1) ∧
  (∀ p, Nat.Prime p → p ≤ m → ∀ n, 0 < n → w (p*n) = z p * w n) ∧
  (0 < m → ∀ M : ℕ, (M:ℝ) ≤ m*X → variation w M ≤ X / (m+1))

lemma ready_zero (z : ℕ → ℂ) (X : ℝ) : Ready z X 0 (fun _ => 1) :=
  ⟨by simp, fun p hp h => by have := hp.pos; omega, by simp⟩

lemma ready_eventually (m : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ z : ℕ → ℂ, (∀ p, p.Prime → ‖z p‖ = 1) →
      ∃ w, Ready z X m w := by
  let d := (m:ℝ)+1
  have hd : 1 ≤ d := by dsimp [d]; simp
  have hd' : 0 < d := zero_lt_one.trans_le hd
  let P := (range (m+1)).filter Nat.Prime
  have hp : ∀ p ∈ P, Nat.Prime p := fun _ h => (mem_filter.mp h).2
  have hc : (P.card:ℝ) ≤ d := by
    have h : P.card ≤ m+1 := (card_filter_le ..).trans_eq (card_range _)
    unfold d
    exact_mod_cast h
  let δ := 1/(4*d^3)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := by
    rw [show δ = _ from rfl,div_le_iff₀ (by positivity)]
    linarith [one_le_pow₀ hd (n := 3)]
  obtain ⟨T,hT,ht⟩ := uniform hp hδ hδ'
  filter_upwards [eventually_ge_atTop 1, log_eventually hT hd'
    (show 0 < 1/(2*d) by positivity)] with X hX hl z hz
  have hx : 0 < X := by linarith
  have hu : ∀ p ∈ P, ‖z p‖ = 1 := fun p h => hz p (hp p h)
  obtain ⟨t,ht',hw⟩ := ht z hu
  refine ⟨tuned P z t, tuned_unit hu t, fun p hpr h n hn =>
    tuned_prime hpr (mem_filter.mpr ⟨mem_range.mpr (by omega),hpr⟩) hn z t, ?_⟩
  intro _ M hM
  have hb : ((M:ℝ)+1) ≤ d*X := by unfold d; linarith
  refine (tuned_variation hp hu hδ.le (fun p h => (hw p h).le) M).trans ?_
  have h₁ : 2 * (P.card * (((M:ℝ)+1)*δ)) ≤ 1/(2*d) * X := by
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul hc (mul_le_mul_of_nonneg_right hb hδ.le) (by positivity) hd'.le)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    unfold δ
    field_simp
    norm_num
  have h₂ : |t| * Real.log (M+1:ℕ) ≤ 1/(2*d) * X := by
    have htM : (1:ℝ) ≤ (M+1:ℕ) := by push_cast; simp
    exact (mul_le_mul ht' (Real.log_le_log (by positivity) (by push_cast; exact hb))
      (Real.log_nonneg htM) hT).trans hl
  exact (add_le_add h₁ h₂).trans_eq (show _ = X/d by field_simp; ring)

/-- Uniform mean invariance under every bounded shift, on all constant
multiples of the reference scale. -/
def Slow (X : ℕ → ℝ) (w : ℕ → ℕ → ℂ) : Prop :=
  ∀ a : ℕ, ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in atTop, ∀ M : ℕ, (M:ℝ) ≤ B*X i →
      ∑ n ∈ Ioc 0 M, ‖w i (n+a) - w i n‖ ≤ ε * X i

theorem slow_solution {X : ℕ → ℝ} (hX : Tendsto X atTop atTop) (z : ℕ → ℕ → ℂ)
    (hz : ∀ i p, Nat.Prime p → ‖z i p‖ = 1) :
    ∃ w : ℕ → ℕ → ℂ, (∀ i n, ‖w i n‖ = 1) ∧
      (∀ p, Nat.Prime p → ∀ᶠ i in atTop, ∀ n, 0 < n → w i (p*n) = z i p * w i n) ∧
      Slow X w := by
  classical
  let R := fun i m => ∃ w, Ready (z i) (X i) m w
  let m := fun i => Nat.findGreatest (R i) i
  have hm : Tendsto m atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop k,hX.eventually (ready_eventually k)] with i hi he
    exact Nat.le_findGreatest hi (he (z i) (hz i))
  have hr (i) : R i (m i) := Nat.findGreatest_spec (Nat.zero_le i) ⟨_,ready_zero ..⟩
  choose w hw using hr
  refine ⟨w,fun i => (hw i).1,?_,?_⟩
  · intro p hp
    filter_upwards [hm.eventually_ge_atTop p] with i hi
    exact (hw i).2.1 p hp hi
  intro a B hB ε hε
  have hm' := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hm
  filter_upwards [hm.eventually_gt_atTop 0,hm'.eventually_ge_atTop (B+a),
    hm'.eventually_ge_atTop (a/ε),hX.eventually_ge_atTop 1] with i hi hl hc h M hM
  change B+a ≤ (m i:ℝ) at hl
  change (a:ℝ)/ε ≤ (m i:ℝ) at hc
  have hx : 0 < X i := by linarith
  have hs : (↑(M+a):ℝ) ≤ (m i:ℝ)*X i := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hl hx.le]
  refine (variation_shift (w i) (M := M) (a := a) le_rfl).trans
    ((mul_le_mul_of_nonneg_left ((hw i).2.2 hi _ hs) (Nat.cast_nonneg a)).trans ?_)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hc) hx.le]

end Chowla.Tuning
