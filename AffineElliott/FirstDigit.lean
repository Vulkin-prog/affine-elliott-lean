module

public import AffineElliott.PrimePacket

/-! # Comparing a local mean with the first residue digit -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k p n : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {Z : Fin k → ℕ → ℂ} {u : ℂ}

def digit (p : ℕ) (u : ℂ) (n : ℕ) := if p ∣ n then u else 1

theorem digit_weight (p : ℕ) (hu : ‖u‖ = 1) : Weight p (digit p u) := by
  constructor
  · intro n
    simp [digit]
  intro n
  unfold digit
  split <;> simp [hu]

theorem valuation_digit (hp : p.Prime) (hn : 0 < n) (he : ¬p^2 ∣ n) (u : ℂ) :
    valuationPhase p u n = digit p u n := by
  rw [hp.pow_dvd_iff_le_factorization hn.ne'] at he
  rw [valuationPhase,digit]
  split
  · rename_i hd
    have h := hp.factorization_pos_of_dvd hn.ne' hd
    rw [show n.factorization p = 1 by omega,pow_one]
  · rename_i hd
    rw [Nat.factorization_eq_zero_of_not_dvd hd,pow_zero]

theorem digit_loss (hp : p.Prime) (hu : ‖u‖ = 1) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖digit p u n - positivePart (valuationPhase p u) n‖ ≤
      2 * (N:ℝ)/(p:ℝ)^2 := by
  have h := multiples_sum N (pow_pos hp.pos 2)
  rw [Nat.cast_pow] at h
  rw [mul_div_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hn' := (mem_Ioc.mp hn).1
  rw [positivePart,ite_eq_right hn'.ne']
  split
  · exact (norm_sub_le _ _).trans ((add_le_add ((digit_weight p hu).2 n)
      ((valuation_phase p hu).2 _ hn').le).trans_eq (by norm_num))
  · rename_i he
    rw [valuation_digit hp hn' he,sub_self,norm_zero,mul_zero]

def digitMean (a : Fin k → ℕ) (b : Fin k → ℤ) (p : ℕ) (Z : Fin k → ℕ → ℂ) :=
  cycle p (periodicProduct p a b (fun _ => 1) (fun j => digit p (Z j p)))

theorem digit_sample (ha : Forms a b) (hp : p.Prime)
    (hz : ∀ j, ‖Z j p‖ = 1) {N : ℕ} (hN : formSize a b ≤ N) (hd : p ∣ N) :
    ‖digitMean a b p Z - dyadicAverage a b N (fun _ => 1)
      (fun j => valuationPhase p (Z j p))‖ ≤ (2*k*formSize a b)/(p:ℝ)^2 := by
  let F := fun j => digit p (Z j p)
  let w : ℕ → ℂ := fun _ => 1
  have h₀ := (formSize_pos a b).trans_le hN
  have hN' : (0:ℝ) < N := by positivity
  have h := lin_in_scale ha (Nat.cast_le.mpr hN) (natural_scale N)
  have he : digitMean a b p Z = joint a b F w (Ico N (N+N)) / N := by
    rw [← periodicProduct_joint hp.pos (fun j => (digit_weight p (hz j)).1) w
      (fun n hn j => (mem_Ioc.mp (h n hn j)).1)]
    rw [cycle_Ico (product_periodic (Weight.unit p).1 (fun j => (digit_weight p (hz j)).1) a b)
      hp.pos N hd,mul_div_cancel_left₀ _ (by exact_mod_cast h₀.ne')]
    rfl
  rw [he,dyadicAverage,← sub_div,norm_div,Complex.norm_natCast,div_le_iff₀ hN']
  rw [← Nat.cast_mul,Nat.floor_natCast] at h
  apply (joint_change ha (Weight.unit 1) h (F:=F)
    (fun j n _ => (digit_weight p (hz j)).2 n) (fun j n hn => by
      rw [positivePart,ite_eq_right hn.ne']; exact (valuation_phase p (hz j)).1.2.1 n hn)).trans
  refine (sum_le_sum (fun j _ => digit_loss hp (hz j) (formSize a b*N))).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  ring

theorem digit_error (ha : Forms a b) (hp : p.Prime) (hz : ∀ j, ‖Z j p‖ = 1) :
    ‖primeMean a b p Z - digitMean a b p Z‖ ≤ (2*k*formSize a b)/(p:ℝ)^2 := by
  have hf (j) := valuation_based p (hz j)
  have ht := ((finiteMean_limit ha one_pos hp.pos (Weight.unit 1) hf).sub
    (tendsto_const_nhds (x:=digitMean a b p Z))).norm
  have hu := (capCost_zero a b).add (tendsto_const_nhds (x:=(2*k*formSize a b)/(p:ℝ)^2))
  rw [zero_add] at hu
  apply le_of_tendsto_of_tendsto ht hu
  refine Eventually.of_forall fun J => ?_
  let N := capPeriod 1 p J * formSize a b
  have hN : formSize a b ≤ N := Nat.le_mul_of_pos_left _ (capPeriod_pos one_pos hp.pos _)
  have h₁ := block_sample ha one_pos hp.pos (Weight.unit 1) hf J hN (dvd_mul_right _ _)
  have hd : p ∣ N := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_pow_self p (by omega : J+3 ≠ 0)) 1) _
  have h₂ := digit_sample ha hp hz hN hd
  rw [norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)

end
end AffineElliott
end
