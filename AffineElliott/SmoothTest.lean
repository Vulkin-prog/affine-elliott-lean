module

public import AffineElliott.Halasz
public import AffineElliott.SmallPart

/-! # Smoothing cutoff and the distance of a twisted mean -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {N q : ℕ} {f : ℕ → ℂ} {y U : ℝ}

/-- Completely multiplicative truncation that removes every prime above y. -/
def truncateAt (y : ℝ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if smooth y n = n then f n else 0

theorem complete_truncate (y : ℝ) (hf : CompleteDisk f) :
    CompleteDisk (truncateAt y f) := by
  refine ⟨by simp [truncateAt,smooth,hf.1],fun n hn => ?_,fun n m hn hm => ?_⟩
  · unfold truncateAt
    split
    · exact hf.2.1 n hn
    simp
  simp only [truncateAt,smooth_mul_eq_self hn hm,hf.2.2 n m hn hm]
  by_cases e : smooth y n = n <;> by_cases g : smooth y m = m <;> simp [e,g]

theorem sum_truncate (f w : ℕ → ℂ) (y : ℝ) (v : ℕ) :
    ∑ n ∈ Ioc 0 v, truncateAt y f n * w n =
    ∑ n ∈ (Ioc 0 v).filter (fun n => smooth y n = n), f n * w n := by
  simp only [truncateAt,sum_filter,ite_mul,zero_mul]

theorem truncate_distance (hf : CompleteDisk f) (hy : 1 ≤ y)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    distSq f (twist χ t) (min y N) ≤ distSq (truncateAt y f) (twist χ t) N := by
  have he : distSq f (twist χ t) (min y N) =
      distSq (truncateAt y f) (twist χ t) (min y N) := by
    refine sum_congr rfl fun p hp => ?_
    have e := (primes_mem (show 0 ≤ min y N from le_min (zero_le_one.trans hy) (by positivity))).mp hp
    simp only [truncateAt,smooth_of_le e.1.pos (le_min_iff.mp e.2).1,ite_true]
  rw [he]
  exact distance_mono (complete_truncate _ hf).disk _ _ (min_le_right _ _)

theorem band_distance (hf : CompleteDisk f) (χ : DirichletCharacter ℂ q)
    (t : ℝ) {z : ℝ} (h : z ≤ y) :
    distSq f (twist χ t) y ≤ distSq f (twist χ t) z +
    2 * ∑ p ∈ primes y \ primes z, 1/(p:ℝ) := by
  rw [add_comm,← sub_le_iff_le_add,distSq,distSq,← sum_sdiff_eq_sub (primes_mono h),mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (summand_budget hf.disk χ t
    (mem_filter.mp (mem_sdiff.mp hp).1).2).2 (by positivity)

/-- Extension from the selected smooth length costs only a logarithm of the
window ratio, even when y is much smaller than N. -/
theorem truncate_cost : ∃ C : ℝ, 0 ≤ C ∧ ∀ U y : ℝ, 2 ≤ U → 1 ≤ y → 2*U ≤ log y →
    ∀ v : ℕ, log y / U - 1 ≤ log v → ∀ f, CompleteDisk f →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s t : ℝ),
    distSq f (twist (χ.ringHomComp (starRingEnd ℂ)) (t-s)) y ≤
    distSq (fun n => truncateAt y f n * twist χ s n) (arch t) v +
      2 * log U + C := by
  obtain ⟨B,hB,h⟩ := band_mertens
  refine ⟨2*B+2,by positivity,?_⟩
  intro U y hU hy hs v hv f hf q χ s t
  rw [twist_dist]
  let ξ := χ.ringHomComp (starRingEnd ℂ)
  have hx := truncate_distance (N:=v) hf hy ξ (t-s)
  have hu : 0 < U := by linarith
  have hlog := log_nonneg (show 1 ≤ U by linarith)
  rcases le_total y (v:ℝ) with l|l
  · rw [min_eq_left l] at hx
    linarith
  rw [min_eq_right l] at hx
  have h₁ : log y ≤ U*(log v+1) := (div_le_iff₀' hu).mp (show log y / U ≤ log v + 1 by linarith)
  have h₂ : 1 ≤ log v := by nlinarith
  have h₃ : 2 ≤ (v:ℝ) := by
    by_contra! r
    have e : v ≤ 1 := by have : v < 2 := by exact_mod_cast r
                         omega
    interval_cases v <;> norm_num at h₂
  have h₄ := (abs_le.mp (h _ _ h₃ l)).2
  have h₅ := log_le_log (show 0 < log y by linarith) (show log y ≤ 2*U*log v by nlinarith)
  rw [log_mul (by positivity) (by linarith),log_mul (by norm_num) hu.ne'] at h₅
  have h₆ := band_distance hf ξ (t-s) l
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end
end AffineElliott
end
