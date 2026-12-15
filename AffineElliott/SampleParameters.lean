module

public import AffineElliott.SampleEstimate

/-! # Choosing a fixed divisor family before taking the limit in X -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- Numerical conditions for the prediction and information costs to be
small at the same time. -/
def SampleCosts (s : ℕ) (η U V ρ τ : ℝ) :=
  0 < U ∧ 0 < V ∧ 0 < ρ ∧ ρ ≤ 1/4 ∧ 0 < τ ∧
  2*τ^2 * (1+(ρ^s)^2*V) ≤ 4*η*(τ*ρ^s) ∧ ρ/U ≤ η*(τ*ρ^s)

theorem choose_cost (s : ℕ) {η U V ρ : ℝ} (hη : 0 < η) (hU : 0 < U) (hV : 0 < V)
    (hρ : 0 < ρ) (hu : ρ ≤ 1/4) (hz : 1 ≤ (ρ^s)^2*V) (ha : ρ*V ≤ η^2*U) :
    ∃ τ, SampleCosts s η U V ρ τ := by
  let τ := η / (ρ^s*V)
  have hτ : 0 < τ := by unfold τ; positivity
  have he : τ * ρ^s * V = η := by
    rw [mul_assoc]
    exact div_mul_cancel₀ _ (by positivity)
  refine ⟨τ,hU,hV,hρ,hu,hτ,?_,?_⟩
  · calc
      _ ≤ 2 * τ^2 * (2 * ((ρ^s)^2*V)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4*(τ*ρ^s*V)*(τ*ρ^s) := by ring
      _ = _ := by rw [he]
  · apply le_of_mul_le_mul_right _ hV
    rw [div_mul_eq_mul_div,mul_assoc η,he,div_le_iff₀ hU]
    simpa [sq] using ha

theorem sign_costs_eventually (s : ℕ) {c γ η : ℝ} (hγ : 0 < γ)
    (hc : (8*s+2:ℝ)*γ ≤ c) (hη : 0 < η) :
    ∀ᶠ Q : ℕ in atTop, ∃ ρ τ, SampleCosts s η (exp ((c-γ)*log (log Q)^2))
      (exp ((c+γ)*log (log Q)^2)) ρ τ := by
  have hll : Tendsto (fun Q : ℕ => log (log Q)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h₀ : Tendsto (fun Q : ℕ => 2*γ*log (log Q)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0) |>.comp hll).const_mul_atTop (by positivity)
  have he := tendsto_exp_neg_atTop_nhds_zero.comp h₀
  filter_upwards [he.eventually (gt_mem_nhds (show 0 < (1/4:ℝ) by norm_num)),
    he.eventually (gt_mem_nhds (show 0 < η^2 by positivity))] with Q hq ht
  let t := log (log Q)^2
  have ht' : 0 ≤ t := sq_nonneg _
  change exp (-(2*γ*t)) < 1/4 at hq
  change exp (-(2*γ*t)) < η^2 at ht
  let ρ := exp (-(4*γ*t))
  have hρ : 0 < ρ := exp_pos _
  refine ⟨ρ,choose_cost s hη (exp_pos _) (exp_pos _) hρ ?_ ?_ ?_⟩
  · exact (exp_le_exp.mpr (by nlinarith)).trans hq.le
  · unfold ρ
    rw [← exp_natCast_mul, sq (exp _),← exp_add,← exp_add, one_le_exp_iff]
    change 0 ≤ ↑s * -(4*γ*t) + ↑s * -(4*γ*t) + (c+γ)*t
    nlinarith [mul_le_mul_of_nonneg_right hc ht']
  · have heq : ρ * exp ((c+γ)*t) = exp (-(2*γ*t)) * exp ((c-γ)*t) := by
      unfold ρ
      rw [← exp_add,← exp_add]
      congr 1
      ring
    exact heq.le.trans (mul_le_mul_of_nonneg_right ht.le (exp_pos _).le)

/-- All choices are fixed while the ambient scale tends to infinity. -/
theorem choose_sample (s : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (Q : ℕ) (A : Finset ℕ) (U V ρ τ : ℝ), 0 < Q ∧
      DivisorSupply A Q U V η ∧ SampleCosts s η U V ρ τ := by
  obtain ⟨c,hc,h⟩ := divisor_supply
  let γ := c/(8*s+2)
  have hγ : 0 < γ := by unfold γ; positivity
  have he : (8*s+2:ℝ)*γ = c := mul_div_cancel₀ _ (by positivity)
  have hg : γ < c := by nlinarith [(Nat.cast_nonneg (α:=ℝ) s)]
  obtain ⟨Q,⟨A,hA⟩,⟨ρ,τ,hc'⟩,hQ⟩ :=
    ((h γ hγ hg η hη).and ((sign_costs_eventually s hγ he.le hη).and (eventually_gt_atTop 0))).exists
  exact ⟨Q,A,_,_,ρ,τ,hQ,hA,hc'⟩

end
end AffineElliott
end
