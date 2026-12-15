module

public import AffineElliott.WideSeparation
public import AffineElliott.PhaseFactor

/-! # Characters with arbitrary phase values at primes dividing a small integer -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {q Q p : ℕ} {X ε : ℝ} {f : ℕ → ℂ}

def CharacterAway (Q : ℕ) (χ : DirichletCharacter ℂ q) (f : ℕ → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬p ∣ Q → f p = χ p

theorem CharacterAway.unit {χ : DirichletCharacter ℂ q} [NeZero q]
    (hf : CharacterAway Q χ f) (h : CompleteDisk f) {n : ℕ} (hn : 0 < n) (hc : n.Coprime Q) :
    f n = χ n := by
  have hh : CompleteDisk (fun d : ℕ => χ d) :=
    ⟨by simp,fun _ _ => χ.norm_le_one _,fun _ _ _ _ => by simp⟩
  refine h.agree hh hn (fun p hp => ?_)
  obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp hp
  exact hf _ pr (pr.coprime_iff_not_dvd.mp (hc.of_dvd_left dvd))

theorem exceptional_cost (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ Q : ℕ, 0 < Q → (Q:ℝ) ≤ X →
    ∑ p ∈ Q.primeFactors, 1/(p:ℝ) ≤ ε * log (log X) := by
  filter_upwards [low_cost (by norm_num : (0:ℝ) < 1) (half_pos hε),
    loglog_grows.eventually_ge_atTop (2/ε),loglog_grows.eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop 1] with X he hl hr' hh
  rw [rpow_one] at he
  have hr : 2 ≤ log (log X)*ε := (div_le_iff₀ hε).mp hl
  intro Q hq hq'
  let S := Q.primeFactors.filter fun p : ℕ => (p:ℝ) ≤ log X
  have h₁ : ∑ p ∈ S, 1/(p:ℝ) ≤ ε/2 * log (log X) := by
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)).trans he
    intro p hp
    exact (primes_mem (zero_le_one.trans hh)).mpr
      ⟨(Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
  have h₂ : ∑ p ∈ Q.primeFactors \ S, 1/(p:ℝ) ≤ 1 := by
    rw [← mul_le_mul_iff_left₀ (zero_lt_one.trans_le hh),one_mul,sum_mul]
    apply le_trans _ (log_le_log (Nat.cast_pos.mpr hq) hq')
    rw [← sum_factor_log hq]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      (sdiff_subset) (fun p hp _ => mul_nonneg (by positivity) (log_nonneg
        (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le))))
    intro p hp
    obtain ⟨hp,h⟩ := mem_sdiff.mp hp
    have h₃ := lt_of_not_ge fun k => h (mem_filter.mpr ⟨hp,k⟩)
    have h₄ : 1 ≤ (Q.factorization p:ℝ) := by exact_mod_cast prime_power_pos hp
    have h₅ := log_le_log (zero_lt_one.trans_le hh) h₃.le
    have h₆ : 1 ≤ log p := by linarith
    rw [div_mul_eq_mul_div,one_mul]
    exact ((div_le_one (zero_lt_one.trans_le (hh.trans h₃.le))).mpr h₃.le).trans (one_le_mul_of_one_le_of_one_le h₄ h₆)
  rw [sum_sdiff_eq_sub (show S ⊆ Q.primeFactors from filter_subset _ _)] at h₂
  linarith

theorem exceptional_distance (hQ : 0 < Q) (hf : Phase f)
    {χ : DirichletCharacter ℂ q} (he : CharacterAway Q χ f) (X : ℝ) :
    distSq f (twist χ 0) X ≤ 2 * ∑ p ∈ Q.primeFactors, 1/(p:ℝ) := by
  let S := (primes X).filter fun p => p ∣ Q
  have hs : S ⊆ Q.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2,hQ.ne'⟩
  have e : ∑ p ∈ S, charge f (twist χ 0) p = distSq f (twist χ 0) X := by
    refine sum_subset (filter_subset _ _) fun p hp h => ?_
    have hh := he p (mem_filter.mp hp).2 (fun hd => h (mem_filter.mpr ⟨hp,hd⟩))
    simp [charge,twist,← hh,hf.cancel (mem_filter.mp hp).2.pos]
  rw [← e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => by positivity)) (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [charge,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right
    (summand_budget hf.1.disk χ _ (mem_filter.mp (mem_filter.mp hp).1).2).2 (by positivity)

end
end AffineElliott
end
