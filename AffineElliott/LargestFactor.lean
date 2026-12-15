module

public import AffineElliott.PrimeLists
public import AffineElliott.DickmanIntegral

/-! # Identification of the first coordinate and intrinsic prime thresholds -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


def plusPrime (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)

variable {p n m : ℕ} {X θ : ℝ}

theorem plusPrime_pos (n : ℕ) : 0 < plusPrime n := lt_of_lt_of_le one_pos (le_max_left _ _)

@[simp] theorem plusPrime_one : plusPrime 1 = 1 := by simp [plusPrime]

theorem plusPrime_mul (hp : p.Prime) (hm : 0 < m) :
    plusPrime (p*m) = max p (plusPrime m) := by
  simp only [plusPrime,Nat.primeFactors_mul hp.ne_zero hm.ne', hp.primeFactors, sup_union,
    sup_singleton, id_eq]
  exact max_left_comm _ _ _

theorem plusPrime_prime (hn : 1 < n) : (plusPrime n).Prime ∧ plusPrime n ∣ n := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  have h := Nat.mem_primeFactors.mpr ⟨hp,hd,(zero_lt_one.trans hn).ne'⟩
  have he : plusPrime n = n.primeFactors.sup id :=
    max_eq_right (hp.one_le.trans (le_sup (f:=id) h))
  obtain ⟨q,hq,hq'⟩ := exists_mem_eq_sup n.primeFactors ⟨p,h⟩ id
  rw [he,hq']
  exact ⟨(Nat.mem_primeFactors.mp hq).1,(Nat.mem_primeFactors.mp hq).2.1⟩

theorem plusPrime_largest (hp : p.Prime) (hd : p ∣ n) (hn : 0 < n) : p ≤ plusPrime n :=
  (le_sup (f:=id) (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩)).trans (le_max_right _ _)

theorem log_max_nat (hp : 0 < p) (hm : 0 < m) :
    max (log p) (log m) = log (max p m : ℕ) := by
  rcases le_total p m with h|h
  · rw [max_eq_right h,max_eq_right (log_le_log (by positivity) (Nat.cast_le.mpr h))]
  rw [max_eq_left h,max_eq_left (log_le_log (by positivity) (Nat.cast_le.mpr h))]

theorem topMass_primeProfile (hX : 1 ≤ X) (hn : 0 < n) :
    topMass (primeProfile X n) = log (plusPrime n) / log X := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 1
    · simp [h,topMass]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    have hm := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have he : p*(n/p) = n := Nat.mul_div_cancel' hd
    have hhead : topMass (primeProfile X n) =
        max (log p/log X) (topMass (primeProfile X (n/p))) := by
      conv_lhs => rw [← he, primeProfile_mul hX hp hm]
      rfl
    rw [hhead, ih _ (Nat.div_lt_self hn hp.one_lt) hm, max_div_div_right (log_nonneg hX),
      log_max_nat hp.pos (plusPrime_pos _), ← plusPrime_mul hp hm, he]

theorem topMass_primeList (hn : 0 < n) :
    topMass (primeList n) = log (plusPrime n) / log n :=
  topMass_primeProfile (by exact_mod_cast hn) hn

theorem plusPrime_threshold (hn : 1 < n) (θ : ℝ) :
    θ < topMass (primeList n) ↔ (n:ℝ)^θ < plusPrime n := by
  have h : (1:ℝ) < n := by exact_mod_cast hn
  have h' := zero_lt_one.trans h
  have hp := plusPrime_pos n
  rw [topMass_primeList (zero_lt_one.trans hn), lt_div_iff₀ (log_pos h),
    ← log_rpow h', log_lt_log_iff (by positivity) (by positivity)]

end
end AffineElliott
end
