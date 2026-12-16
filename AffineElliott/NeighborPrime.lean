module

public import AffineElliott.NeighborCost

/-! # A local correlation bound with an explicit square-divisor error -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace RoughPair

def pairFactor (p : ℕ) (t : ℝ) :=
  primeMean stepSlope stepShift p (fun i => arch (-opposite t i))

def primeLoss (p : ℕ) (t : ℝ) :=
  2 * ((1 - (arch t p).re) / (p:ℝ)) + 4 / (p:ℝ)^2

variable {p N : ℕ} {t : ℝ}

theorem re_le_one (hp : p.Prime) (t : ℝ) : (arch t p).re ≤ 1 :=
  (Complex.re_le_norm _).trans_eq ((arch_phase _).2 _ hp.pos)

theorem primeLoss_nonneg (hp : p.Prime) (t : ℝ) : 0 ≤ primeLoss p t := by
  have := sub_nonneg.mpr (re_le_one hp t)
  unfold primeLoss
  positivity

theorem dyadic_first (hp : p.Prime) (hd : p^2 ∣ N) (hn : 0 < N) (t : ℝ) :
    1 - (dyadicAverage stepSlope stepShift N (fun _ => 1)
      (fun i => valuationPhase p (arch (-opposite t i) p))).re ≤ primeLoss p t := by
  let F (n : ℕ) := valuationPhase p (arch (-t) p) n * valuationPhase p (arch t p) (n+1)
  have hh : dyadicAverage stepSlope stepShift N (fun _ => 1)
      (fun i => valuationPhase p (arch (-opposite t i) p)) =
      (∑ n ∈ Ico N (N+N), F n) / (N:ℂ) := by
    rw [dyadicAverage,joint]
    congr 1
    refine sum_congr rfl fun n h => ?_
    have hx := hn.trans_le (mem_Ico.mp h).1
    have he : ((n:ℤ)+1).toNat = n+1 := by omega
    simp [F,Fin.prod_univ_two,stepSlope,stepShift,opposite,lin,positivePart,he,hx.ne']
  have hl := local_sum hp ((arch_phase (-t)).2 _ hp.pos) hd hn 0
  have hr := local_sum hp ((arch_phase t).2 _ hp.pos) hd hn 1
  rw [arch_neg,Complex.conj_re] at hl
  have hb : (∑ n ∈ Ico N (N+N), (1 - (F n).re)) ≤ primeLoss p t * N := by
    simp_rw [F,split_neighbors hp]
    rw [sum_add_distrib]
    simp only [Nat.add_zero] at hl
    rw [arch_neg]
    exact (add_le_add hl hr).trans_eq (by unfold primeLoss; ring)
  rw [sum_sub_distrib,sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul,mul_one] at hb
  rw [hh,← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.re_sum,sub_div' (by positivity)]
  rw [one_mul,div_le_iff₀ (by positivity)]
  exact hb

theorem prime_loss (hp : p.Prime) (t : ℝ) : 1 - ‖pairFactor p t‖ ≤ primeLoss p t := by
  apply le_of_forall_pos_le_add
  intro ε he
  let F := fun i => valuationPhase p (arch (-opposite t i) p)
  obtain ⟨P,hP,h⟩ := finiteMean_residue step_forms one_pos hp.pos (Weight.unit 1)
    (fun i => valuation_based p ((arch_phase (-opposite t i)).2 _ hp.pos)) ε he
  let N := P * (p^2 * formSize stepSlope stepShift)
  have h₁ : formSize stepSlope stepShift ≤ N :=
    (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)).trans (Nat.le_mul_of_pos_left _ hP)
  have h₂ : p^2 ∣ N := dvd_mul_of_dvd_right (dvd_mul_right ..) _
  have h₃ := dyadic_first hp h₂ ((formSize_pos ..).trans_le h₁) t
  have h₄ : (dyadicAverage stepSlope stepShift N (fun _ => 1) F).re - ‖pairFactor p t‖ ≤ ε := by
    apply le_trans (sub_le_sub_left (Complex.re_le_norm _) _)
    rw [← Complex.sub_re]
    apply (Complex.re_le_norm _).trans
    rw [norm_sub_rev]
    exact h N h₁ (dvd_mul_right ..)
  change 1 - (dyadicAverage stepSlope stepShift N (fun _ => 1) F).re ≤ _ at h₃
  linarith

end RoughPair

end
end AffineElliott
end
