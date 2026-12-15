module

public import AffineElliott.RankedLists
public import AffineElliott.Factors

/-! # Ordered prime logarithms and the exact cost of truncation -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- Logarithms repeated according to prime multiplicity. -/
def logFactors (n : ℕ) := n.primeFactorsList.map fun p : ℕ => log (p:ℝ)

/-- The common denominator may differ from the integer being sampled. -/
def primeProfile (X : ℝ) (n : ℕ) : Profile := (log X)⁻¹ • ranked (logFactors n)

/-- The intrinsic normalization of §6. -/
def primeList (n : ℕ) := primeProfile n n

variable {m n p : ℕ} {X : ℝ}

theorem logFactors_nonneg (n : ℕ) : ∀ x ∈ logFactors n, 0 ≤ x := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactorsList hp).one_lt.le)

theorem logFactors_mul (hm : 0 < m) (hn : 0 < n) :
    (logFactors (m*n)).Perm (logFactors m ++ logFactors n) := by
  simpa [logFactors] using (Nat.perm_primeFactorsList_mul hm.ne' hn.ne').map (fun p : ℕ => log (p:ℝ))

theorem logFactors_sum (n : ℕ) : (logFactors n).sum = log n := by
  induction n using Nat.recOnMul with
  | zero => simp [logFactors]
  | one => simp [logFactors]
  | prime p hp => simp [logFactors, Nat.primeFactorsList_prime hp]
  | mul m n hm hn =>
    rcases Nat.eq_zero_or_pos m with rfl|hm'
    · simp [logFactors]
    rcases Nat.eq_zero_or_pos n with rfl|hn'
    · simp [logFactors]
    rw [(logFactors_mul hm' hn').sum_eq, List.sum_append, hm, hn, Nat.cast_mul,
      log_mul (by positivity) (by positivity)]

theorem primeProfile_ranked (hX : 1 ≤ X) (n : ℕ) :
    primeProfile X n = ranked (n.primeFactorsList.map fun p : ℕ => log (p:ℝ) / log X) := by
  rw [primeProfile, ← ranked_smul (logFactors_nonneg _) (inv_nonneg.mpr (log_nonneg hX))]
  simp [logFactors, Function.comp_def, div_eq_inv_mul]

@[simp] theorem primeProfile_one (X : ℝ) : primeProfile X 1 = 0 := by
  simp [primeProfile, logFactors]

theorem primeProfile_norm (hX : 1 ≤ X) (n : ℕ) :
    ‖primeProfile X n‖ = log n / log X := by
  rw [primeProfile, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (log_nonneg hX)),
    ranked_norm (logFactors_nonneg _), logFactors_sum, div_eq_inv_mul]

theorem primeProfile_small (hX : 1 < X) (hn : 0 < n) (h : (n:ℝ) ≤ X) :
    ‖primeProfile X n‖ ≤ 1 := by
  rw [primeProfile_norm hX.le]
  exact (div_le_one (log_pos hX)).mpr (log_le_log (by positivity) h)

theorem primeProfile_rescale {Y : ℝ} (hY : 1 < Y) (X : ℝ) (n : ℕ) :
    primeProfile X n = (log Y / log X) • primeProfile Y n := by
  have h := log_pos hY
  simp only [primeProfile, smul_smul]
  congr 1
  rw [div_eq_inv_mul, mul_assoc, mul_inv_cancel₀ h.ne', mul_one]

theorem primeProfile_change {Y : ℝ} (hY : 1 < Y) (X : ℝ) (n : ℕ) :
    dist (primeProfile X n) (primeProfile Y n) =
      |log Y / log X - 1| * ‖primeProfile Y n‖ := by
  rw [primeProfile_rescale hY, dist_eq_norm, ← Real.norm_eq_abs, ← norm_smul, sub_smul, one_smul]

theorem primeList_change (hn : 1 < n) (X : ℝ) :
    dist (primeProfile X n) (primeList n) = |log n / log X - 1| := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  rw [primeList, primeProfile_change hn', primeProfile_norm hn'.le, div_self (log_pos hn').ne',
    mul_one]

theorem primeProfile_mul (hX : 1 ≤ X) (hp : p.Prime) (hm : 0 < m) :
    primeProfile X (p*m) = insertMass (log p / log X) (primeProfile X m) := by
  have hh : logFactors p = [log p] := by simp [logFactors, Nat.primeFactorsList_prime hp]
  have h := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp.one_lt.le)
  rw [primeProfile, primeProfile, ranked_perm (logFactors_mul hp.pos hm), hh,
    List.singleton_append, ranked_cons h (logFactors_nonneg m), div_eq_inv_mul,
    insertMass_smul (inv_nonneg.mpr (log_nonneg hX))]

/-- Exact loss of ℓ¹ mass on removing the small factors. -/
theorem primeProfile_delete (hX : 1 ≤ X) (y : ℝ) (hn : 0 < n) :
    dist (primeProfile X n) (primeProfile X (rough y n)) = log (smooth y n) / log X := by
  obtain ⟨hs,hr⟩ := parts_pos y hn
  have hm : ∀ i, primeProfile X (rough y n) i ≤ primeProfile X n i := by
    intro i
    have h := ranked_append (logFactors_nonneg (smooth y n)) (logFactors_nonneg (rough y n)) i
    rw [← ranked_perm (logFactors_mul hs hr), parts_mul y hn] at h
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (log_nonneg hX))
  have hn' : ∀ i, 0 ≤ primeProfile X (rough y n) i :=
    fun i => mul_nonneg (inv_nonneg.mpr (log_nonneg hX))
      (ranked_nonneg (logFactors_nonneg (rough y n)) i)
  have he : log n = log (smooth y n) + log (rough y n) := by
    rw [← log_mul (by positivity) (by positivity), ← Nat.cast_mul, parts_mul y hn]
  rw [profile_mono_dist hn' hm, primeProfile_norm hX, primeProfile_norm hX, he, add_div,
    add_sub_cancel_right]

end
end AffineElliott
end
