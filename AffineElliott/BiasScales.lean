module

public import AffineElliott.PrimeBias

/-! # Repeated losses forced by a persistent prime correlation -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Bias
variable {f h : ℕ → ℂ} {η K X Y c : ℝ} {q : ℕ}

def earlier (c X : ℝ) := exp (exp (c*log (log X)))

theorem earlier_limit (hc : 0 < c) : Tendsto (earlier c) atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_exp_atTop.comp
    (loglog_grows.const_mul_atTop hc))

theorem earlier_eq (c X : ℝ) : log (log (earlier c X)) = c*log (log X) := by
  rw [earlier,log_exp,log_exp]

theorem earlier_le (hc : c ≤ 1) (hx : 1 < X) (hL : 0 ≤ log (log X)) :
    earlier c X ≤ X := by
  have h := exp_le_exp.mpr (exp_le_exp.mpr (mul_le_of_le_one_left hL hc))
  rwa [exp_log (log_pos hx),exp_log (by linarith)] at h

/-- A large correlation at the upper endpoint must cost a fixed amount
of squared distance on this interval of primes. -/
theorem loss (hf : MultiplicativeDisk f) (hh : MultiplicativeDisk h)
    (χ : DirichletCharacter ℂ q) (t : ℝ) (hη : 0 < η)
    (hX : 0 < log (log X)) (hY : 0 ≤ Y) (hy : Y ≤ X)
    (hxsum : (∑ p ∈ primes X, 1/(p:ℝ)) ≤ 2*log (log X))
    (hysum : (∑ p ∈ primes Y, 1/(p:ℝ)) ≤ 2*log (log Y))
    (hyl : 0 ≤ log (log Y))
    (hc : 4*K * log (log Y) ≤ (η/4)^2 * log (log X))
    (hb : η*√(log (log X)) ≤ ‖value f h X‖)
    (hu : ‖value (twist χ t) h X‖ ≤ η/2 * √(log (log X)))
    (hd : distSq f (twist χ t) X ≤ K) :
    η^2/64 ≤ distSq f (twist χ t) X - distSq f (twist χ t) Y := by
  have hg := (twist_disk χ t).disk
  have hm := distance_mono hf χ t hy
  have hy' : ‖residual f (twist χ t) h Y‖ ≤ η/4 * √(log (log X)) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,sq_sqrt hX.le]
    exact (energy_upper hf hg hh hY hysum (nonnegative hf χ t Y)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm.trans hd)
        (by norm_num : (0:ℝ) ≤ 4)) hyl).trans hc)
  have hx' : η/2 * √(log (log X)) ≤ ‖residual f (twist χ t) h X‖ := by
    unfold residual
    linarith [norm_le_norm_sub_add (value f h X) (value (twist χ t) h X)]
  have hn : η/4 * √(log (log X)) ≤
      ‖residual f (twist χ t) h X - residual f (twist χ t) h Y‖ := by
    linarith [norm_le_norm_sub_add (residual f (twist χ t) h X) (residual f (twist χ t) h Y)]
  have he := (pow_le_pow_left₀ (by positivity) hn 2).trans ((energy hf hg hh hy).trans
    (mul_le_mul_of_nonneg_left hxsum (mul_nonneg (by norm_num) (sub_nonneg.mpr hm))))
  rw [mul_pow,sq_sqrt hX.le] at he
  apply le_of_mul_le_mul_right _ hX
  linarith

/-- Every prescribed number of disjoint losses occurs once the scale is
large enough and all model biases up to it are small enough. -/
theorem repeated_loss (hf : MultiplicativeDisk f) (hh : MultiplicativeDisk h)
    (hη : 0 < η) (hK : 0 < K) (hb : ∀ᶠ X : ℝ in atTop, η * √(log (log X)) ≤ ‖value f h X‖)
    (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ),
      distSq f (twist χ t) X ≤ K →
      (∀ Y : ℝ, 0 ≤ Y → Y ≤ X → ‖value (twist χ t) h Y‖ ≤ ε * √(log (log X))) →
      n * (η^2/64) ≤ distSq f (twist χ t) X := by
  induction n with
  | zero =>
    refine ⟨1,one_pos,Eventually.of_forall fun X q χ t _ _ => ?_⟩
    simpa using nonnegative hf χ t X
  | succ n ih =>
    obtain ⟨ε,hε,hi⟩ := ih
    let c := min 1 ((η/4)^2/(4*K))
    have hc : 0 < c := by unfold c; positivity
    have hu : 4*K*c ≤ (η/4)^2 := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    have he := earlier_limit hc
    refine ⟨min (η/2) (ε * √c),by positivity,?_⟩
    filter_upwards [he.eventually hi,he.eventually log_upper,log_upper,hb,
      loglog_grows.eventually_gt_atTop 0,eventually_gt_atTop 1]
      with X hi' hm' hm hb' hx hx' q χ t hd hlow
    have hl := earlier_le (show c ≤ 1 from min_le_left ..) hx' hx.le
    have hh' := hi' q χ t ((distance_mono hf χ t hl).trans hd)
      (fun Y hy hy' => (hlow Y hy (hy'.trans hl)).trans (by
        rw [earlier_eq,Real.sqrt_mul hc.le,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)))
    have he' := loss hf hh χ t hη hx (by unfold earlier; positivity) hl hm hm'
      (by rw [earlier_eq]; positivity)
      (by rw [earlier_eq,← mul_assoc]; exact mul_le_mul_of_nonneg_right hu hx.le)
      hb' ((hlow X (by linarith) le_rfl).trans
        (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))) hd
    rw [Nat.cast_succ]
    linarith

end Bias

end
end AffineElliott
end
