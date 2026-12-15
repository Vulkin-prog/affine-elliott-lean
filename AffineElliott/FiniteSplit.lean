module

public import AffineElliott.FiniteModel

/-! # The arithmetic factor and its block decomposition -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M B Q : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {s : Fin k → PhaseSite} {c : Fin k → Candidate} {w : ℕ → ℂ} {z δ : ℝ}

/-- The finite-prime factor of the model correlation in Section 4. -/
def arithmeticMean (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (s : Fin k → PhaseSite)
    (c : Fin k → Candidate) (w : ℕ → ℂ) (z : ℝ) :=
  finiteMean a b M (modelLevel (blockLevel M c) z) w (fun j => (c j).finitePart (s j) z)

theorem arithmetic_bound (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (s : Fin k → PhaseSite) (c : Fin k → Candidate) (z : ℝ) :
    ‖arithmeticMean a b M s c w z‖ ≤ 1 :=
  finiteMean_bound ha hM (modelLevel_pos (blockLevel_pos hM _) z) hw
    (fun j => (c j).finite_based (s j) z (candidate_dvd _ c j))

theorem arithmetic_split (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (s : Fin k → PhaseSite) (c : Fin k → Candidate) (hz : 0 ≤ z)
    (hQ : 0 < Q) (hMQ : M ∣ Q) (hd : ∀ i, (c i).q ∣ Q) :
    arithmeticMean a b M s c w z =
      finiteMean a b M Q w (fun j => (c j).basePart (s j) z Q) *
      ∏ p ∈ otherPrimes z Q, primeMean a b p (fun j => (c j).errorPhase (s j)) := by
  have hf (j) := (c j).base_based (s j) z (hd j)
  have hg (j) (p) (hp : p ∈ otherPrimes z Q) :=
    ((c j).error_phase (s j)).2 p (other_prime hp).pos
  have hs (p) (hp : p ∈ otherPrimes z Q) : p.Prime ∧ ¬p ∣ M*Q := by
    obtain ⟨pr,_,e⟩ := (other_mem hz).mp hp
    exact ⟨pr,fun h => e ((pr.dvd_mul.mp h).elim (fun he => he.trans hMQ) id)⟩
  rw [← finiteMean_packet ha hM hQ hw hf hs hg]
  exact finiteMean_change ha hM (modelLevel_pos (blockLevel_pos hM _) z) (modelLevel_pos hQ z) hw
    (fun j => (c j).finite_based (s j) z (candidate_dvd _ c j))
    (fun j => extend_packet (hf j) (hg j)) (fun j _ hn => (c j).finite_split (s j) hz (hd j) hn)

theorem factors_large (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hz : 0 ≤ z) (hQ : 0 < Q) (hMQ : M ∣ Q) (hd : ∀ i, (c i).q ∣ Q)
    (h : δ ≤ ‖arithmeticMean a b M s c w z‖) :
    δ ≤ ‖finiteMean a b M Q w (fun j => (c j).basePart (s j) z Q)‖ ∧
    δ ≤ ‖∏ p ∈ otherPrimes z Q, primeMean a b p (fun j => (c j).errorPhase (s j))‖ := by
  rw [arithmetic_split ha hM hw s c hz hQ hMQ hd,norm_mul] at h
  refine ⟨h.trans (mul_le_of_le_one_right (norm_nonneg _) ?_),
    h.trans (mul_le_of_le_one_left (norm_nonneg _) (finiteMean_bound ha hM hQ hw
      (fun j => (c j).base_based (s j) z (hd j))))⟩
  refine prod_unit_bound (fun p hp => finiteMean_bound ha one_pos (other_prime hp).pos
    (Weight.unit 1) (fun j => valuation_based p ?_))
  exact ((c j).error_phase (s j)).2 p (other_prime hp).pos

theorem level_upper {i : Fin k} (hB : B ≤ (c i).q) (he : ∀ j, (c j).q ≤ (c i).q) :
    blockLevel B c ≤ (c i).q ^ (k+1) := by
  rw [blockLevel,pow_succ']
  apply Nat.mul_le_mul hB
  have hov : (∏ j, (c j).q) ≤ ∏ _j : Fin k, (c i).q :=
    prod_le_prod₀ (fun j _ => Nat.zero_le _) (fun j _ => he j)
  simpa using hov

end
end AffineElliott
end
