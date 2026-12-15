module

public import AffineElliott.FixedMean
public import AffineElliott.DriftScales
public import AffineElliott.FiniteModel

/-! # Recovering the middle prime range from a large scalar factor -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {α δ X z y : ℝ} {s : PhaseSite} {f g : ℕ → ℂ}

theorem middle_supported (hf : Phase f) (z y : ℝ) {n : ℕ} (hn : 0 < n) :
    middlePart z y f (smooth y n) = middlePart z y f n := by
  have hh := middle_phase z y hf
  refine (low_phase y hh).1.agree hh.1 hn ?_
  intro p hp
  have pr := (Nat.mem_primeFactors.mp hp).1
  rw [low_prime hh _ pr]
  split
  · rfl
  · rename_i h
    rw [middle_prime hf _ _ pr,ite_eq_right (fun e => h e.2)]

theorem amplitude_expression (s : PhaseSite) (c : Candidate) (X z : ℝ) :
    s.amplitude X z c.H = tmean 0 X
      (marked s.cutoff (middlePart z s.cutoff (c.errorPhase s)) (ratio s.B c.H)) := by
  refine tmean_congr _ _ fun n hn => ?_
  rw [marked,positivePart,ite_eq_right hn.ne',middle_supported (c.error_phase s) _ _ hn]
  rfl

theorem amplitude_inverse (hGRH : DirichletLNonvanishingRightOfHalf)
    (hα : 0 < α) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ (s : PhaseSite) (c : Candidate),
      s.admissible X α → δ ≤ ‖s.amplitude X (splitScale X α) c.H‖ →
      ∃ τ : ℝ, |τ| < 400 ∧
        distSq (middlePart (splitScale X α) s.cutoff (c.errorPhase s)) (arch τ) s.cutoff ≤ C := by
  obtain ⟨C,hC,h⟩ := fixed_mean_inverse hα hδ
  refine ⟨C,hC,?_⟩
  filter_upwards [h,pin_correction hGRH (show 0 < α/3 by positivity) C,
    tendsto_log_atTop.eventually_ge_atTop 1] with X he hp hl
  intro s c hs hd
  rw [amplitude_expression] at hd
  have hg := middle_phase (splitScale X α) s.cutoff (c.error_phase s)
  obtain ⟨τ,hτ,hf⟩ := he _ hs.1 hs.2 _ _ hg.1 (s.ratio_bound c.phase) hd
  have hz : splitScale X α ≤ s.cutoff :=
    (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hl (by linarith : α/3 ≤ α))).trans hs.1
  refine ⟨τ,hp _ _ le_rfl hz hs.2 _ hg.1 ?_ τ hτ hf,hf⟩
  intro p hq
  obtain ⟨pr,h₁⟩ := (primes_mem (by unfold splitScale; positivity : 0 ≤ splitScale X α)).mp hq
  rw [middle_prime (c.error_phase s) _ _ pr,ite_eq_right (fun e => not_lt.mpr h₁ e.1)]

theorem distance_triangle {h : ℕ → ℂ} (hf : CompleteDisk f) (hg : CompleteDisk g)
    (hh : CompleteDisk h) (y : ℝ) :
    distSq f h y ≤ 2*distSq g f y + 2*distSq g h y := by
  rw [distSq,distSq,distSq,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have pr := (mem_filter.mp hp).2.pos
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right
    (discrepancy_triangle (hg.2.1 p pr) (hf.2.1 p pr) (hh.2.1 p pr)) (by positivity)

theorem middle_gap (hf : Phase f) (hz : 0 ≤ z) (hzy : z ≤ y) :
    distSq (middlePart z y f) f y = distSq f (fun _ => 1) z := by
  have h : (primes y).filter (fun p : ℕ => (p:ℝ) ≤ z) = primes z := by
    ext p
    rw [mem_filter,primes_mem (hz.trans hzy),primes_mem hz]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hzy⟩,h.2⟩⟩
  rw [distSq,distSq,← h,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨pr,hp'⟩ := (primes_mem (hz.trans hzy)).mp hp
  rw [middle_prime hf _ _ pr]
  by_cases he : (p:ℝ) ≤ z
  · simp [he,not_lt.mpr he]
  simp [he,hp',lt_of_not_ge he,hf.cancel pr.pos]

theorem recover_distance (hf : Phase f) (hz : 0 ≤ z) (hzy : z ≤ y) (t : ℝ) :
    distSq f (arch t) y ≤ 2*distSq f (fun _ => 1) z +
      2*distSq (middlePart z y f) (arch t) y := by
  rw [← middle_gap hf hz hzy]
  exact distance_triangle hf.1 (middle_phase _ _ hf).1 (arch_phase _).1 y

end
end AffineElliott
end
