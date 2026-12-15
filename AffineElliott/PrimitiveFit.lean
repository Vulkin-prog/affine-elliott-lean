module

public import AffineElliott.Separation

/-! # Bounded loss on primes at a polylogarithmic level -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open DirichletCharacter
variable {q : ℕ} {A ε : ℝ} {f : ℕ → ℂ}

theorem prefix_mertens : ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y →
    |(∑ p ∈ primes y, 1/(p:ℝ)) - log (log y)| ≤ C := by
  obtain ⟨C,h⟩ := OAI.TwoPointCorrelations.primeReciprocalInput
  exact ⟨C,fun y hy => by rw [primes_sieve]; exact h y hy⟩

theorem low_cost (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∑ p ∈ primes ((log X)^A), 1/(p:ℝ) ≤ ε*log (log X) := by
  obtain ⟨C,h⟩ := prefix_mertens
  filter_upwards [(log_power_grows hA).eventually_ge_atTop 2,loglog_grows.eventually_gt_atTop 0,
    loglog_grows.eventually (loglog_little hε (log A + C)),
    tendsto_log_atTop.eventually_gt_atTop 0] with X hx hr he hl
  have hv := (abs_le.mp (h _ hx)).2
  rw [log_rpow hl,log_mul hA.ne' hr.ne'] at hv
  linarith

/-- Uniform cost for arbitrary changes to the low primes. -/
theorem distance_edited {y Y : ℝ} (hY : 0 ≤ Y) (hf : CompleteDisk f)
    {g h : ℕ → ℂ} (hg : CompleteDisk g) (hh : CompleteDisk h)
    (he : ∀ p : ℕ, p.Prime → Y < p → g p = h p) :
    distSq f h y ≤ distSq f g y + 2 * ∑ p ∈ primes Y, 1/(p:ℝ) := by
  let T := (primes y).filter fun p : ℕ => (p:ℝ) ≤ Y
  have hs : T ⊆ primes Y := fun p hp =>
    (primes_mem hY).mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
  have hv := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℝ)) hs
    (fun p _ _ => by positivity)
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hv
    (show (0:ℝ) ≤ 2 by norm_num)) _)
  unfold T
  rw [distSq,distSq,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have pr := (mem_filter.mp hp).2
  split
  · refine le_add_of_nonneg_of_le (charge_nonneg hf hg pr) ?_
    rw [← mul_div_assoc,mul_one]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h₁ := Complex.abs_re_le_norm (f p * conj (h p))
    rw [norm_mul,Complex.norm_conj] at h₁
    have h₂ := h₁.trans ((mul_le_of_le_one_right (norm_nonneg _)
      (hh.2.1 p pr.pos)).trans (hf.2.1 p pr.pos))
    linarith [(abs_le.mp h₂).1]
  · rename_i l
    rw [he p pr (lt_of_not_ge l),mul_zero,add_zero]

theorem replace_primitive (hf : CompleteDisk f) [NeZero q] (χ : DirichletCharacter ℂ q)
    {Y : ℝ} (hq : (q:ℝ) ≤ Y) (t y : ℝ) :
    distSq f (twist χ.primitiveCharacter t) y ≤
      distSq f (twist χ t) y + 2 * ∑ p ∈ primes Y, 1/(p:ℝ) := by
  refine distance_edited ((Nat.cast_nonneg _).trans hq) hf (twist_disk _ _) (twist_disk _ _) ?_
  intro p hp h
  have e : q < p := by exact_mod_cast hq.trans_lt h
  rw [twist,twist,primitive_value χ (Nat.coprime_of_lt_prime (NeZero.ne q) e hp)]

/-- Paper's candidate condition with an explicit exponent for the box. -/
def HasFit (f : ℕ → ℂ) (X y A ε : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ (log X)^A ∧ ∃ χ : DirichletCharacter ℂ q,
    χ.IsPrimitive ∧ ∃ t : ℝ, |t| ≤ X^A ∧ distSq f (twist χ t) y ≤ ε * log (log X)

theorem primitive_fit {y X t : ℝ} (hf : CompleteDisk f) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : (q:ℝ) ≤ (log X)^A) (ht : |t| ≤ X^A)
    (hd : distSq f (twist χ t) y + 2 * ∑ p ∈ primes ((log X)^A), 1/(p:ℝ) ≤ ε * log (log X)) :
    HasFit f X y A ε :=
  ⟨χ.conductor,Nat.pos_of_ne_zero χ.conductor_ne_zero,
    (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)).trans hq,
    χ.primitiveCharacter,χ.primitiveCharacter_isPrimitive,t,ht,
    (replace_primitive hf χ hq t y).trans hd⟩

end
end AffineElliott
end
