module

public import AffineElliott.FiniteInverse
public import AffineElliott.Amplitude

/-! # Uniformly bounded conductor and distance after a bounded change of height -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ : ℝ}

theorem restore_twist (s : PhaseSite) (c : Candidate) (τ y : ℝ) :
    distSq s.f (twist c.χ (c.t+τ)) y ≤ distSq (c.errorPhase s) (arch τ) y + 2*c.q := by
  let T := otherPrimes y c.q
  have ht : T ⊆ primes y := filter_subset _ _
  have hr : ∑ p ∈ T, charge s.f (twist c.χ (c.t+τ)) p ≤ distSq (c.errorPhase s) (arch τ) y := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht (fun p hp _ =>
      charge_nonneg (c.error_phase s).1 (arch_phase τ).1 (mem_filter.mp hp).2))
    refine sum_le_sum fun p hp => ?_
    have h := other_prime hp
    have hc := h.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2
    have e : twist c.χ (c.t+τ) p = c.H p * arch τ p := by
      rw [Candidate.H,fullTwist_unit _ _ h.pos hc,twist,twist,
        ← arch_eq h.pos,← arch_eq h.pos,arch_add,mul_assoc]
    simp only [charge,Candidate.errorPhase,ratio,e,map_mul,mul_assoc,le_refl]
  have h : ∑ p ∈ primes y \ T, charge s.f (twist c.χ (c.t+τ)) p ≤ 2*c.q := by
    refine omitted_cost c.pos ?_ ?_
    · intro p hp
      obtain ⟨l,r⟩ := mem_sdiff.mp hp
      exact by_contra fun he => r (mem_filter.mpr ⟨l,he⟩)
    · intro p hp
      have pr := (mem_filter.mp (mem_sdiff.mp hp).1).2
      rw [charge,div_le_iff₀ (Nat.cast_pos.mpr pr.pos)]
      linarith [(summand_budget s.phase.1.disk c.χ (c.t+τ) pr).2,
        show (1:ℝ) ≤ p by exact_mod_cast pr.one_le]
  rw [sum_sdiff_eq_sub ht] at h
  change ∑ p ∈ primes y, charge s.f (twist c.χ (c.t+τ)) p ≤ _
  linarith

theorem model_corrections (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ (s : Fin k → PhaseSite) (c : Fin k → Candidate) (w : ℕ → ℂ), Weight M w →
    (∀ i, (s i).admissible X α) →
    δ ≤ ‖arithmeticMean a b M s c w (splitScale X α)‖ →
    (∀ i, δ ≤ ‖(s i).amplitude X (splitScale X α) (c i).H‖) →
    ∀ i, ((c i).q:ℝ) ≤ C ∧ ∃ τ : ℝ, |τ| < 400 ∧
      distSq (s i).f (twist (c i).χ ((c i).t+τ)) (s i).cutoff ≤ C := by
  obtain ⟨D,hD,h⟩ := finite_inverse hGRH ha hM hδ
  obtain ⟨E,hE,he⟩ := amplitude_inverse hGRH hα hδ
  refine ⟨4*D+2*E,by linarith,?_⟩
  filter_upwards [he,tendsto_log_atTop.eventually_ge_atTop 1] with X hm hl
  intro s c w hw had hf ham i
  have hz : 0 ≤ splitScale X α := (exp_pos _).le
  have hy : splitScale X α ≤ (s i).cutoff :=
    (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hl (by linarith : α/3 ≤ α))).trans (had i).1
  obtain ⟨hq,hd⟩ := h s c w hw _ hz hf i
  obtain ⟨τ,hτ,ht⟩ := hm (s i) (c i) (had i) (ham i)
  refine ⟨by linarith,τ,hτ,?_⟩
  apply (restore_twist (s i) (c i) τ _).trans
  have hg := recover_distance ((c i).error_phase (s i)) hz hy τ
  linarith only [hg,ht,hd,hq]

def perturbationCost (v : Fin k → ℝ) : ℝ :=
  400 * ∑ l : Fin k, ∑ j, |(v j)^l.val|

theorem resonance_add {t v τ : Fin k → ℝ} {X C : ℝ} (hx : 1 ≤ X)
    (ht : Resonance v t X C) (hτ : ∀ i, |τ i| < 400) :
    Resonance v (fun j => t j+τ j) X (C+perturbationCost v) := by
  intro l
  have hh : |moment v τ l| ≤ perturbationCost v := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ j, 400 * |v j ^ l.val| := by
        refine sum_le_sum fun j _ => ?_
        rw [abs_mul,mul_comm]
        exact mul_le_mul_of_nonneg_right (hτ j).le (abs_nonneg _)
      _ ≤ _ := by
        rw [← mul_sum,perturbationCost]
        exact mul_le_mul_of_nonneg_left (single_le_sum (f:=fun r : Fin k => ∑ j, |v j ^ r.val|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ l)) (by norm_num)
  have e : moment v (fun j => t j + τ j) l = moment v t l + moment v τ l := by
    simp only [moment,mul_add,sum_add_distrib]
  rw [e,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ht l) (hh.trans
    (le_mul_of_one_le_right ((abs_nonneg _).trans hh) (one_le_pow₀ hx))))

end
end AffineElliott
end
