module

public import AffineElliott.ResidueApprox
public import AffineElliott.RealWave

/-! # The separation formula from cancellation on short-period tests -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M D : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {q : Fin k → ℕ}
  {χ : (i : Fin k) → DirichletCharacter ℂ (q i)} {F : Fin k → ℕ → ℂ} {w v : ℕ → ℂ}
  {X A α η z r ε : ℝ} {c J : ℂ} {I : Finset ℕ}

theorem short_cut (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hx : (formSize a b:ℝ) ≤ X) (hi : InScale X I)
    (hq : ∀ i, 0 < q i) (χ : (i : Fin k) → DirichletCharacter ℂ (q i))
    (hf : ∀ i, MultiplicativeDisk (F i))
    (hm : (D:ℝ)^(2*k) ≤ X^η) (hp : ∀ d ∈ cutBox k D, (cutPeriod M q d:ℝ) ≤ X^η)
    (ht : ShortTest X η v I J) :
    ‖joint a b (fun i => charCut (χ i) D (F i)) (fun n => w n * v n) I -
      cutMean a b M w χ F D * J‖ ≤ X / X^η := by
  have hx₀ := (Nat.cast_pos.mpr (formSize_pos a b)).trans_le hx
  have hl := lin_in_scale ha hx hi
  rw [cut_expand hM hq w v χ F D (fun n h i => (mem_Ioc.mp (hl n h i)).1),
    cutMean,sum_mul,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ d ∈ cutBox k D, ‖cutCoefficient χ F d‖ * (X / (X^η)^2) := by
      refine sum_le_sum fun d hd => ?_
      rw [mul_assoc,← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_left
        (ht _ (cutPeriod_pos hM hq hd) (hp d hd) _ (cutTest_weight a b hw χ hd)) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right ((cut_mass χ hf D).trans hm) (by positivity)).trans_eq
        (by field_simp)

/-- Uniform for all bounded multiplicative coefficients that agree with
their chosen characters at prime powers above the split. -/
theorem short_transfer (ha : Forms a b) (hM : 0 < M) (hu : α ≤ 1)
    (A : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (w v : ℕ → ℂ), Weight M w → (∀ n, ‖v n‖ ≤ 1) →
      ∀ (I : Finset ℕ), InScale X I → ∀ J : ℂ, ‖J‖ ≤ 2*X → ShortTest X η v I J →
      ∀ q : Fin k → ℕ, (∀ i, 0 < q i) → (∀ i, (q i:ℝ) ≤ (log X)^A) →
      ∀ (χ : (i : Fin k) → DirichletCharacter ℂ (q i)) (F : Fin k → ℕ → ℂ),
        (∀ i, MatchesAbove (χ i) (F i) (splitScale X α)) →
        ∀ c : ℂ, ResidueMean a b w F c →
        ‖joint a b (fun i => positivePart (F i)) (fun n => w n * v n) I - c * J‖ ≤ ε * X := by
  have he : 0 < ε/4 := by positivity
  filter_upwards [cut_scales a b ha.1 hu he,period_budget k M A hη,
    (tendsto_rpow_atTop hη).eventually_ge_atTop (ε/4)⁻¹,eventually_ge_atTop (formSize a b:ℝ)]
      with X hh hP hX hx
  intro w v hw hv I hi J hJ ht q hq hq' χ F hF c hc
  have hx₀ := (Nat.cast_pos.mpr (formSize_pos a b)).trans_le hx
  obtain ⟨hD,hr,hθ,he'⟩ := hh
  have hz : 0 ≤ splitScale X α := (exp_pos _).le
  have h₁ := cut_joint ha hx hi
    (v:=fun n => w n * v n) (fun n => by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hw.2 n)).trans (hv n)) hF hr hθ hz hD
  have h₂ := short_cut ha hM hw hx hi hq χ (fun i => (hF i).1) hP.1 (hP.2 q hq') ht
  have h₃ := (residue_cut ha hM hw hq hF hr hθ hz hD hc).trans he'
  have h₄ : ‖cutMean a b M w χ F (divCutoff X) * J - c * J‖ ≤ ε/4 * (2*X) := by
    rw [← sub_mul,norm_mul,norm_sub_rev]
    exact mul_le_mul h₃ hJ (norm_nonneg _) he.le
  have h₅ : X / X^η ≤ X * (ε/4) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_le_comm₀ (by positivity) he |>.mpr hX) hx₀.le
  have h := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (h₁.trans (mul_le_mul_of_nonneg_right he' hx₀.le))
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h₂.trans h₅) h₄)))
  exact h.trans_eq (by ring)

end
end AffineElliott
end
