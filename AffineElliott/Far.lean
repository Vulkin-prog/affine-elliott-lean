module

public import AffineElliott.Near

/-! # A common exception for the original site and its model -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {A D α γ ε η : ℝ} {b : ℕ}

def nearby (c : Candidate) (ψ : DirichletCharacter ℂ b) (t X : ℝ) :=
  Aligned c.χ (ψ.ringHomComp (starRingEnd ℂ)) ∧ |c.t+t| ≤ 400+(2*log X)^8

/-- The same exceptional set works for every function matching the site
below z. Primes outside that range need no comparison. -/
theorem localize_test (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 1 ≤ A) (hD : 1 ≤ D) (hγ : 0 < γ) (hη : 0 < η)
    (hα : 8*η ≤ α) (hε : ε+7*η ≤ γ/16) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : PhaseSite) (c : Candidate), s.admissible X α →
    c.fits s X D ε → ∀ z : ℝ, exp ((log X)^γ) ≤ z → z ≤ s.cutoff →
    ∀ (b : ℕ) [NeZero b], (b:ℝ) ≤ (log X)^A → ∀ ψ : DirichletCharacter ℂ b,
    ∀ t : ℝ, |t| ≤ X^A → ∀ x : ℝ, 0 < x → |log x-log X| ≤ A*(log (log X))^2 →
    ∀ f B : ℕ → ℂ, CompleteDisk f → (∀ n, 0 < n → ‖B n‖ ≤ 1) →
    (∀ p ∈ primes z, s.f p = f p) →
    264*x/(log X)^η < ‖tested ψ t x (marked s.cutoff f B)‖ → nearby c ψ t X := by
  filter_upwards [twist_witness hA hη hα,endpoint_growth,eventually_ge_atTop 2,
    tendsto_log_atTop.eventually_ge_atTop 1,
    separate_twists hGRH (show 1 ≤ D+A+A by linarith) hγ] with X hw h₀ hx hl hs
  intro s c had hc z hz hzy b hb hq ψ t ht x hp he f B hf hB ha hh
  obtain ⟨u,hu,hd⟩ := hw _ had.1 had.2 f B hf hB b ψ t x hp he hh
  have hu' := (hu.trans h₀).trans (self_le_rpow_of_one_le (by linarith) hA)
  have hm := difference_box hx hA hu' ht
  have h₁ := (distance_mono s.phase.1.disk c.χ c.t hzy).trans hc.2.2
  have h₂ := (distance_mono hf.disk _ _ hzy).trans hd
  have h₃ := mul_le_mul_of_nonneg_right hε (log_nonneg hl)
  have he' : 1 ≤ X := by linarith
  obtain ⟨e,k⟩ := hs z hz (hzy.trans had.2) s.f f s.phase.1 hf ha c.q b
    (hc.1.trans (rpow_le_rpow_of_exponent_le hl (by linarith)))
    (hq.trans (rpow_le_rpow_of_exponent_le hl (by linarith))) c.χ
    (ψ.ringHomComp (starRingEnd ℂ)) c.t (u-t)
    (hc.2.1.trans (rpow_le_rpow_of_exponent_le he' (by linarith)))
    (hm.trans (rpow_le_rpow_of_exponent_le he' (by linarith))) (by linarith only [h₁,h₂,h₃])
  refine ⟨e,?_⟩
  rw [abs_lt] at k
  rw [abs_le] at hu ⊢
  constructor <;> linarith

theorem far_saving (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 1 ≤ A) (hD : 1 ≤ D) (hγ : 0 < γ) (hη : 0 < η)
    (hα : 8*η ≤ α) (hε : ε+7*η ≤ γ/16) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : PhaseSite) (c : Candidate), s.admissible X α →
    c.fits s X D ε → ∀ z : ℝ, exp ((log X)^γ) ≤ z → z ≤ s.cutoff →
    ∀ (b : ℕ) [NeZero b], (b:ℝ) ≤ (log X)^A → ∀ ψ : DirichletCharacter ℂ b,
    ∀ t : ℝ, |t| ≤ X^A → ∀ x : ℝ, 0 < x → |log x-log X| ≤ A*(log (log X))^2 →
    ¬nearby c ψ t X → ‖tested ψ t x (s.residual X z c.H)‖ ≤ 264*x/(log X)^η := by
  filter_upwards [localize_test hGRH hA hD hγ hη hα hε,eventually_gt_atTop 0] with X hw hx
  intro s c had hc z hz hzy b hb hq ψ t ht x hp he h
  have hh := hw s c had hc z hz hzy b hq ψ t ht x hp he
  refine tested_bound (tested_subtract s _ X z ψ t x)
    (s.amplitude_bound z c.phase hx) (le_of_not_gt (fun e => h
      (hh s.f s.B s.phase.1 s.bounded (fun _ _ => rfl) e))) ?_
  have hg := (s.model_phase z c.phase).1
  have ee : tested ψ t x (s.model z c.H) =
      tested ψ t x (marked s.cutoff (s.model z c.H) (s.model z c.H)) := by
    rw [unmarked hg.disk]
    exact sum_congr rfl fun n hn => by rw [positivePart,ite_eq_right (mem_Ioc.mp hn).1.ne']
  rw [ee]
  refine le_of_not_gt fun e => h (hh _ _ hg hg.2.1 ?_ e)
  intro p hp
  obtain ⟨pr,hz'⟩ := (primes_mem ((exp_pos _).le.trans hz)).mp hp
  exact (s.model_small c.phase pr.pos hz').symm

end
end AffineElliott
end
