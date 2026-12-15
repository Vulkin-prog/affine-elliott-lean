module

public import AffineElliott.PrimeWeights

/-! # The prime-weighted nilsequence estimate in Lemma 11.3 -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LimitLaw
open MeasureTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {T : Slice Ω} {A B : Set ℚ} {U V : Set Ω} {q : ℚ} {k : ℕ}
  {j : Fin k → ℚ} {c : Fin k → Bool} {f : Ω → ℂ}
open ErdosGRH
open Chowla (Signal)
variable {X : ℕ → ℝ} {s : ℕ → Signal} {d : ℕ → ℕ → ℂ}

open Chowla.Direct (NativeWord)
variable {P r : ℕ} {Q ε : ℝ}

def correlations (T : Slice Ω) (P r : ℕ) (Q : ℝ) (y : Ω) : Set ℝ :=
  insert 0 {x | ∃ w, NativeWord r Q w ∧
    ‖(range P).expect fun v => (weight T P v y:ℂ) * T.letter v y * w v‖ = x}

theorem normalized (T : Slice Ω) (hP : 0 < P) (r : ℕ) (Q : ℝ) (y : Ω) :
    sSup (correlations T P r Q y) = maximum T (weight T P) r Q P y / P := by
  have hp : 0 < (P:ℝ) := by exact_mod_cast hP
  have ub : ∀ x ∈ correlations T P r Q y, x ≤ maximum T (weight T P) r Q P y / P := by
    rintro _ (rfl|⟨w,hw,rfl⟩)
    · exact div_nonneg (peak_nonneg ..) hp.le
    rw [expect_eq_sum_div_card,card_range,norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (le_csSup (values_bdd ..)
      (Set.mem_insert_of_mem _ ⟨w,hw,rfl⟩)) hp.le
  have h : BddAbove (correlations T P r Q y) := ⟨_,ub⟩
  refine le_antisymm (csSup_le ⟨_,Set.mem_insert ..⟩ ub) ((div_le_iff₀ hp).mpr ?_)
  apply csSup_le ⟨_,Set.mem_insert ..⟩
  rintro _ (rfl|⟨w,hw,rfl⟩)
  · exact mul_nonneg (le_csSup h (Set.mem_insert ..)) hp.le
  have he := le_csSup h (Set.mem_insert_of_mem _
    (show _ ∈ {x | ∃ w, NativeWord r Q w ∧
      ‖(range P).expect fun v => (weight T P v y:ℂ) * T.letter v y * w v‖ = x} from ⟨w,hw,rfl⟩))
  rw [expect_eq_sum_div_card,card_range,norm_div,Complex.norm_natCast] at he
  exact (div_le_iff₀ hp).mp he

theorem band_nonempty (hP : 0 < P)
    (hp : (P:ℝ) ≤ 8*log P * (Chowla.Law.primes P).card) :
    (Chowla.Law.primes P).Nonempty := by
  by_contra! he
  simp [he,hP.ne'] at hp

/-- Uniform in the choice of the original array and the subsequential law.
It suffices that the ratio of endpoints be at most 5/2. In particular
the slice (2P,5P] is covered for every sufficiently large P. -/
theorem marked_law (hGRH : DirichletLNonvanishingRightOfHalf)
    (hr : 1 ≤ r) (hQ : 0 ≤ Q) (hε : 0 < ε) :
    ∀ᶠ P : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsFiniteMeasure μ] {T : Slice Ω} {X : ℕ → ℝ} {s : ℕ → Signal} {d : ℕ → ℕ → ℂ},
      ArrayControl X s → (∀ i n, 0 < n → ‖d i n‖ = 1) →
      IsLimit μ T X s d → 2*T.hi ≤ 5*T.lo →
      |∫ y, sSup (correlations T P r Q y) ∂μ| < ε := by
  filter_upwards [eventually_gt_atTop 0,Chowla.Sieve.eventually_prime_count,
    uniform_average hr hQ hε] with P hP hp ha
  intro Ω _ μ _ T X s d hs hd ht hl
  simp_rw [normalized T hP]
  exact ha (centered hGRH hs hd ht) (prime_estimates ht hs.1 hl (band_nonempty hP hp) hp)

end LimitLaw

end
end AffineElliott
end
