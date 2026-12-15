module

public import AffineElliott.Model

/-! # A finite change of measure using only first mixed products -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- The cutoff depends on the score only, never on the unknown observation. -/
def capScore (τ : ℝ) (t : ℂ) : ℂ :=
  if τ * ‖t‖ ≤ 1/2 then (τ:ℂ) * t else 0

theorem capScore_norm {τ : ℝ} (hτ : 0 ≤ τ) (t : ℂ) : ‖capScore τ t‖ ≤ 1/2 := by
  unfold capScore
  split
  · rwa [norm_mul,Complex.norm_real,Real.norm_of_nonneg hτ]
  · norm_num

theorem log_small {x : ℝ} (hx : |x| ≤ 1/2) : x ≤ 2*x^2 + log (1+x) := by
  have hl := (abs_le.mp hx).1
  have h0 : 0 < 1+x := by linarith
  have hu : x - 2*x^2 ≤ 1 - (1+x)⁻¹ := by
    rw [← one_div, le_sub_comm, div_le_iff₀ h0]
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 1+2*x)]
  linarith [one_sub_inv_le_log_of_pos h0]

theorem capScore_pos {τ : ℝ} (hτ : 0 ≤ τ) {z : ℂ} (hz : ‖z‖ ≤ 1) (t : ℂ) :
    0 < 1 + (z * capScore τ t).re := by
  have he := Complex.abs_re_le_norm (z * capScore τ t)
  rw [norm_mul] at he
  have h := (abs_le.mp (he.trans
    ((mul_le_of_le_one_left (norm_nonneg _) hz).trans (capScore_norm hτ t)))).1
  linarith

theorem capScore_bound {τ : ℝ} (hτ : 0 ≤ τ) {z : ℂ} (hz : ‖z‖ ≤ 1) (t : ℂ) :
    τ * (z*t).re ≤ 2*τ^2*‖t‖^2 + log (1 + (z * capScore τ t).re) := by
  have h : |τ * (z*t).re| ≤ τ * ‖t‖ := by
    rw [abs_mul,abs_of_nonneg hτ]
    apply mul_le_mul_of_nonneg_left _ hτ
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hz
  unfold capScore
  split
  next ht =>
    rw [mul_left_comm,Complex.re_ofReal_mul]
    have hs := sq_le_sq.mpr (h.trans (le_abs_self _))
    rw [mul_pow τ ‖t‖] at hs
    linarith [log_small (h.trans ht)]
  next ht =>
    rw [mul_zero,Complex.zero_re,add_zero,log_one,add_zero]
    nlinarith [(le_abs_self _).trans h, mul_nonneg (mul_nonneg hτ (norm_nonneg t))
      (show 0 ≤ 2*(τ*‖t‖)-1 by linarith)]

/-- Multilinearity in the observations lets distinct-shift moments evaluate
the reference prediction exactly in the limit. -/
def trial (H : ℕ) (S K : ℕ → ℂ) := ∏ i ∈ range H, (1 + (S i * K i).re)

theorem trial_bound (H : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    {S : ℕ → ℂ} (hs : ∀ i ∈ range H, ‖S i‖ ≤ 1) (T : ℕ → ℂ) :
    τ * (∑ i ∈ range H, (S i * T i).re) ≤ 2*τ^2 * (∑ i ∈ range H, ‖T i‖^2) +
      log (trial H S (fun i => capScore τ (T i))) := by
  unfold trial
  rw [log_prod (fun i hi => (capScore_pos hτ (hs i hi) _).ne'),
    mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i hi => capScore_bound hτ (hs i hi) _

theorem likelihood_row {p q x a b C : ℝ} (hp : 0 < p) (hq : 0 < q) (hx : 0 < x)
    (h : a ≤ b + log x) (hc : log (p/q) ≤ C) :
    p*a ≤ p*b + p*C + q*x - p := by
  have hlog := log_le_sub_one_of_pos (div_pos (mul_pos hq hx) hp)
  rw [log_div (by positivity) hp.ne', log_mul hq.ne' hx.ne'] at hlog
  rw [log_div hp.ne' hq.ne'] at hc
  have hh : a - b - C + 1 ≤ q*x / p := by linarith
  linarith [(le_div_iff₀ hp).mp hh]

/-- Entropy-free comparison of two strictly positive finite distributions. -/
theorem likelihood_sum {Ω : Type*} [Fintype Ω] (p q x a b : Ω → ℝ) {C : ℝ}
    (hp : ∀ ω, 0 < p ω) (hq : ∀ ω, 0 < q ω) (hx : ∀ ω, 0 < x ω)
    (hs : ∑ ω, p ω = 1) (h : ∀ ω, a ω ≤ b ω + log (x ω))
    (hc : ∀ ω, log (p ω / q ω) ≤ C) :
    ∑ ω, p ω * a ω ≤ (∑ ω, p ω * b ω) + C + (∑ ω, q ω * x ω) - 1 := by
  have he := sum_le_sum (s:=univ)
    (fun ω _ => likelihood_row (hp ω) (hq ω) (hx ω) (h ω) (hc ω))
  rwa [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← sum_mul,hs,one_mul] at he

end
end AffineElliott
end
