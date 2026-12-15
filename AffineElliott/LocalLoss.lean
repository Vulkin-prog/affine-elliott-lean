module

public import AffineElliott.PacketLaw

/-! # Local cost in a simultaneous return, with multiplicities -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k p N : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {u : ℂ} {Z : Fin k → ℕ → ℂ}
    {δ : ℝ}

theorem pow_loss (hu : ‖u‖ ≤ 1) (m : ℕ) : ‖u^m-1‖ ≤ m * ‖u-1‖ := by
  simpa [nsmul_eq_mul] using prod_change (range m) (f:=fun _ => u) (g:=fun _ => 1)
    (fun _ _ => hu) (fun _ _ => norm_one.le)

theorem valuation_loss (hp : p.Prime) (hu : ‖u‖ = 1) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖positivePart (valuationPhase p u) n - 1‖ ≤
      2*(N:ℝ)/p * ‖u-1‖ := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (valuation_budget hp N) (norm_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  rw [positivePart,ite_eq_right (mem_Ioc.mp hn).1.ne']
  exact pow_loss hu.le _

def localCost (a : Fin k → ℕ) (b : Fin k → ℤ) : ℝ := k * (2*formSize a b:ℝ)

theorem localCost_pos (ha : Forms a b) : 0 < localCost a b := by
  unfold localCost
  have := ha.1
  have := formSize_pos a b
  positivity

theorem prime_average_loss (ha : Forms a b) (hp : p.Prime)
    (hz : ∀ i, ‖Z i p‖ = 1) (he : ∀ i, ‖Z i p - 1‖ ≤ δ) (hN : formSize a b ≤ N) :
    ‖dyadicAverage a b N (fun _ => 1) (fun i => valuationPhase p (Z i p)) - 1‖ ≤
      localCost a b * δ / p := by
  have hn := (formSize_pos a b).trans_le hN
  have h := lin_in_scale ha (Nat.cast_le.mpr hN) (natural_scale N)
  have hh := joint_change ha (Weight.unit 1) h
    (F:=fun i => positivePart (valuationPhase p (Z i p))) (G:=fun _ _ => 1)
    (fun i n hn => by rw [positivePart,ite_eq_right hn.ne']; exact ((valuation_phase _ (hz i)).2 n hn).le)
    (fun _ _ _ => norm_one.le)
  have eg : joint a b (fun _ _ => 1) (fun _ => 1) (Ico N (N+N)) = (N:ℂ) := by simp [joint]
  rw [eg,← Nat.cast_mul,Nat.floor_natCast] at hh
  rw [dyadicAverage,div_sub' (by exact_mod_cast hn.ne' : (N:ℂ) ≠ 0),mul_one,
    norm_div,Complex.norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr hn)]
  refine hh.trans ?_
  have e (i : Fin k) : ∑ n ∈ Ioc 0 (formSize a b*N), ‖positivePart (valuationPhase p (Z i p)) n - 1‖ ≤
      2*((formSize a b*N:ℕ):ℝ)/p * δ :=
    (valuation_loss hp (hz i) _).trans (mul_le_mul_of_nonneg_left (he i) (by positivity))
  refine (sum_le_sum fun i _ => e i).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,localCost]
  ring

theorem prime_mean_loss (ha : Forms a b) (hp : p.Prime)
    (hz : ∀ i, ‖Z i p‖ = 1) (he : ∀ i, ‖Z i p - 1‖ ≤ δ) :
    ‖primeMean a b p Z - 1‖ ≤ localCost a b * δ / p := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨P,hP,h⟩ := finiteMean_residue ha one_pos hp.pos (Weight.unit 1)
    (fun i => valuation_based p (hz i)) ε hε
  have hn := Nat.le_mul_of_pos_left (formSize a b) hP
  have he' := h _ hn (dvd_mul_right _ _)
  rw [add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add he' (prime_average_loss ha hp hz he hn))

theorem prime_wave_loss (ha : Forms a b) (hp : p.Prime) {t : Fin k → ℝ}
    (he : ∀ i, ‖arch (t i) p - 1‖ ≤ δ) :
    ‖primeMean a b p (fun i => arch (-t i)) - 1‖ ≤ localCost a b * δ / p := by
  apply prime_mean_loss ha hp (fun i => (arch_phase _).2 _ hp.pos)
  intro i
  rw [arch_neg,show conj (arch (t i) p) - 1 = conj (arch (t i) p - 1) by simp,Complex.norm_conj]
  exact he i

end
end AffineElliott
end
