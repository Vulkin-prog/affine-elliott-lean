module

public import AffineElliott.RepairCorrelation
public import AffineElliott.RepairDetection

/-! # Affine detection with approximate prime dilations -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla (Signal)
open Chowla.Terminal (rate rate_pos rate_atTop)
open ErdosGRH
variable {s a₀ M : ℕ} {a : Fin s → ℕ} {b₀ : ℤ} {b : Fin s → ℤ} {δ : ℝ}

/-- Only the prime relations with pn ≤ x (log x)^A are tested. On the
distinguished row the harmonic sum of the errors may be as large as
exp(-(log log log x)^A). At the other sites a fixed tolerance suffices. -/
theorem robust_array_inverse (hGRH : DirichletLNonvanishingRightOfHalf)
    (h₀ : 0 < a₀) (ha : ∀ j, 0 < a j) (hsep : ∀ j, (a₀:ℤ)*b j ≠ a j*b₀)
    (hM : 0 < M) (hδ : 0 < δ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ᶠ x : ℝ in atTop, ∀ (σ : Signal) (F : Fin s → Signal) (w : ℕ → ℂ) (I : Finset ℕ),
      InScale x I → Weight M w →
      DilationBudget σ ((log x)^A) (x*(log x)^A) (1 / rate x A) →
      (∀ j, DilationBudget (F j) A (x*(log x)^A) ε) →
      δ*x ≤ ‖anchoredSum a₀ b₀ a b σ.value (fun j => (F j).value) w I‖ →
      LargeTwistAt x σ A := by
  obtain ⟨A,hA,hi⟩ := finite_array_inverse hGRH h₀ ha hsep hM (half_pos hδ)
  obtain ⟨C,hC,hc,hc'⟩ := common_range a₀ b₀ a b
  let ε := (δ/2) / (((s:ℝ)+1)*C)
  have he : 0 < ε := by unfold ε; positivity
  have hcost : ((s:ℝ)+1)*C*ε = δ/2 := by
    unfold ε
    exact mul_div_cancel₀ _ (by positivity)
  refine ⟨A+1,by omega,ε,he,?_⟩
  filter_upwards [hi, double_rate hA, eventually_gt_atTop (1:ℝ), eventually_ge_atTop C,
    tendsto_log_atTop.eventually_ge_atTop 1, tendsto_log_atTop.eventually_ge_atTop C,
    (rate_atTop (A+1) (by omega)).eventually_ge_atTop (1/ε)]
    with x hw hr hx hx' hl hl' hrate
  intro σ F w I hI hW hσ hF hsum
  have he' : 1 / rate x (A+1) ≤ ε := by
    rw [div_le_iff₀ (rate_pos ..),mul_comm]
    exact (div_le_iff₀ he).mp hrate
  have hb := hσ.weaken (pow_le_pow_right₀ hl (Nat.le_succ A)) le_rfl
  apply recover_twist hx hl hr hb
  apply hw (repaired σ ((log x)^A)) (fun j => repaired (F j) (A:ℝ)) w I hI hW
    (repaired_acts σ _) (fun j => repaired_acts (F j) _)
  have hy : C*x ≤ x*(log x)^(A+1) := by
    have hc₁ := (show C ≤ (log x)^(A+1) from hl'.trans (le_self_pow₀ hl (by omega)))
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left hc₁ (zero_lt_one.trans hx).le
  have hk := repaired_cost h₀ ha hc hc' hx' hI hW hy he.le
    (hb.weaken le_rfl he')
    (fun j => (hF j).weaken (Nat.cast_le.mpr (Nat.le_succ A)) le_rfl)
  rw [hcost] at hk
  have hs := (norm_sub_norm_le _ _).trans hk
  linarith only [hsum,hs]

end
end AffineElliott
end
