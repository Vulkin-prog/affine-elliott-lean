module

public import AffineElliott.ShortWindows
public import AffineElliott.TruncatedPhase
public import AffineElliott.KataiWeights

/-! # Removing errors in prime dilations at finite cost -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla (Signal)
variable {σ : Signal} {n m p N : ℕ} {D Y ε : ℝ}

/-- The error at an integer is charged only once, even if it has several
prime divisors. The majorant may be taken to be the largest local error. -/
def DilationBudget (σ : Signal) (D Y ε : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧
  (∀ p : ℕ, p.Prime → (p:ℝ) ≤ D → ∀ n : ℕ, 0 < n → p*n ≤ ⌊Y⌋₊ →
    ‖σ.value (p*n) - σ.phase p * σ.value n‖ ≤ e (p*n)) ∧
  ∑ n ∈ Ioc 0 ⌊Y⌋₊, e n / (n:ℝ) ≤ ε

/-- Keep the values at rough arguments and insert the phases at small primes. -/
@[instance_reducible] def repaired (σ : Signal) (D : ℝ) : Signal where
  value n := if n = 0 then σ.value 0 else
    fromPrimes σ.phase (smooth D n) * σ.value (rough D n)
  phase := σ.phase
  unit := σ.unit
  bound n := by
    split
    · exact σ.bound _
    next hn =>
      have hw := fromPrimes_phase (f:=σ.phase) (fun p _ => σ.unit p)
      rw [norm_mul,hw.2 _ (parts_pos D (Nat.pos_of_ne_zero hn)).1,one_mul]
      exact σ.bound _

theorem repaired_acts (σ : Signal) (D : ℝ) : ActsTo (repaired σ D) D := by
  intro p hp h n hn
  change (if p*n = 0 then _ else _) = σ.phase p * (if n = 0 then _ else _)
  rw [ite_eq_right (Nat.mul_pos hp.pos hn).ne',ite_eq_right hn.ne',
    smooth_mul D hp.pos hn, rough_mul D hp.pos hn, smooth_prime D hp, rough_prime D hp,
    ite_eq_left h, ite_eq_right (not_lt.mpr h), one_mul,
    fromPrimes_mul _ hp.pos (parts_pos D hn).1, fromPrimes_prime _ hp, mul_assoc]

theorem repaired_rough (h : ∀ p ∈ n.primeFactors, D < (p:ℝ)) (hn : 0 < n) :
    (repaired σ D).value n = σ.value n := by
  have h₁ : smooth D n = 1 := by
    apply prod_eq_one
    intro p hp
    obtain ⟨hm,hl⟩ := mem_filter.mp hp
    exact ((h p hm).not_ge hl).elim
  have hw := fromPrimes_phase (f:=σ.phase) (fun p _ => σ.unit p)
  change (if n = 0 then σ.value 0 else fromPrimes σ.phase (smooth D n) * σ.value (rough D n)) = _
  rw [ite_eq_right hn.ne',h₁,hw.1.1,rough_of_large hn h₁,one_mul]

theorem repaired_point {e : ℕ → ℝ} (he : ∀ n, 0 ≤ e n)
    (hd : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ D → ∀ n : ℕ, 0 < n → p*n ≤ N →
      ‖σ.value (p*n) - σ.phase p * σ.value n‖ ≤ e (p*n)) (hn : 0 < n) (hN : n ≤ N) :
    ‖σ.value n - (repaired σ D).value n‖ ≤ ∑ d ∈ n.divisors, e d := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : ∀ p ∈ n.primeFactors, D < (p:ℝ)
    · rw [repaired_rough h hn,sub_self,norm_zero]
      exact sum_nonneg fun _ _ => he _
    push Not at h
    obtain ⟨p,hp,hD⟩ := h
    obtain ⟨hpr,⟨m,rfl⟩,_⟩ := Nat.mem_primeFactors.mp hp
    have hm := Nat.pos_of_mul_pos_left hn
    have hlt : m < p*m := by nlinarith [hpr.one_lt]
    have hsub : m.divisors ⊆ (p*m).properDivisors := by
      intro d hmem
      have hd' := Nat.dvd_of_mem_divisors hmem
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_right hd' p,
        lt_of_le_of_lt (Nat.le_of_dvd hm hd') hlt⟩
    rw [← Nat.insert_self_properDivisors hn.ne',sum_insert (by simp [Nat.mem_properDivisors])]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (σ.phase p * σ.value m) _).trans
      (add_le_add (hd p hpr hD m hm hN) ?_)
    rw [repaired_acts σ D p hpr hD m hm]
    change ‖σ.phase p * _ - σ.phase p * _‖ ≤ _
    rw [← mul_sub,norm_mul,σ.unit p,one_mul]
    exact (ih m hlt hm (hlt.le.trans hN)).trans
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => he _)

theorem divisor_average {e : ℕ → ℝ} (he : ∀ n, 0 ≤ e n) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, e d ≤
      (N:ℝ) * ∑ d ∈ Ioc 0 N, e d / (d:ℝ) := by
  have h (n : ℕ) (hn : n ∈ Ioc 0 N) :
      ∑ d ∈ n.divisors, e d =
      ∑ d ∈ Ioc 0 N, (if d ∣ n then (1:ℝ) else 0) * e d := by
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
    have hu : n.divisors = (Ioc 0 N).filter (· ∣ n) := by
      ext d
      simp only [Nat.mem_divisors,mem_filter,mem_Ioc]
      exact ⟨fun hd => ⟨⟨Nat.pos_of_dvd_of_pos hd.1 h₁,(Nat.le_of_dvd h₁ hd.1).trans h₂⟩,hd.1⟩,
        fun hd => ⟨hd.2,h₁.ne'⟩⟩
    rw [hu,sum_filter]
    simp only [ite_mul,one_mul,zero_mul]
  rw [sum_congr rfl h,sum_comm,mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (Katai.count_slice N (mem_Ioc.mp hd).1) (he d)).trans_eq ?_
  ring

theorem DilationBudget.prefix (h : DilationBudget σ D Y ε) (hN : N ≤ ⌊Y⌋₊) :
    ∑ n ∈ Ioc 0 N, ‖σ.value n - (repaired σ D).value n‖ ≤ (N:ℝ) * ε := by
  obtain ⟨e,he,hd,hs⟩ := h
  have h₁ : ∑ d ∈ Ioc 0 N, e d / (d:ℝ) ≤ ε :=
    (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hN)
      (fun d _ _ => div_nonneg (he d) (Nat.cast_nonneg d))).trans hs
  exact (sum_le_sum fun _ hn => repaired_point he hd (mem_Ioc.mp hn).1
    ((mem_Ioc.mp hn).2.trans hN)).trans ((divisor_average he N).trans
      (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)))

theorem DilationBudget.of_exact (h : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ D →
    ∀ n : ℕ, 0 < n → p*n ≤ ⌊Y⌋₊ → σ.value (p*n) = σ.phase p * σ.value n)
    (hε : 0 ≤ ε) : DilationBudget σ D Y ε := by
  refine ⟨fun _ => 0,fun _ => le_rfl,?_,by simpa using hε⟩
  intro p hp hd n hn hy
  simp [h p hp hd n hn hy]

theorem DilationBudget.weaken {D' ε' : ℝ} (h : DilationBudget σ D Y ε)
    (hd : D' ≤ D) (he : ε ≤ ε') : DilationBudget σ D' Y ε' := by
  obtain ⟨e,h₁,h₂,h₃⟩ := h
  exact ⟨e,h₁,fun p hp h => h₂ p hp (h.trans hd),h₃.trans he⟩

theorem DilationBudget.twists (h : DilationBudget σ D Y ε) (hε : 0 ≤ ε)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ Y) :
    ‖prefixTwist (repaired σ D) χ t y‖ ≤ ‖prefixTwist σ χ t y‖ + y * ε := by
  rw [add_comm, ← sub_le_iff_le_add]
  refine (norm_sub_norm_le _ _).trans ?_
  rw [norm_sub_rev]
  unfold prefixTwist
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans
    ((h.prefix (Nat.floor_mono hy')).trans (mul_le_mul_of_nonneg_right (Nat.floor_le hy) hε)))
  intro n hn
  rw [mul_assoc,mul_assoc,← sub_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (twist_norm χ t (mem_Ioc.mp hn).1)

end
end AffineElliott
end
