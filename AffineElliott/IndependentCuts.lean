module

public import AffineElliott.PairLimit
public import AffineElliott.Splice

/-! # One pair of tests for all independently varying slow cutoffs -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- Remove the remaining small primes up to the upper endpoint of a range. -/
def Observation.trim (B : Observation) (Y : ℝ) : Observation where
  test d s := B.test (rough Y d) s
  bound _d hd s := B.bound _ (parts_pos Y hd).2 s

theorem Observation.trim_value (B : Observation) {y Y : ℝ} (hy : y ≤ Y) :
    (B.trim Y).value y = B.value Y := by
  funext n
  by_cases hn : n = 0
  · simp [Observation.value,positivePart,hn]
  simp [Observation.value,positivePart,trim,hn,rough_nested hy (Nat.pos_of_ne_zero hn)]

theorem Observation.trim_mean (B : Observation) (X : ℝ) {y Y : ℝ} (hy : y ≤ Y) :
    (B.trim Y).mean X y = B.mean X Y := by
  unfold Observation.mean
  congr 1
  refine sum_congr rfl fun n hn => ?_
  simp only [trim,rough_nested hy (mem_Ioc.mp hn).1]

/-- Even the upper endpoint alone gives a single choice of tests for the full
rectangle of thresholds. The two marginal means are individually small. -/
theorem independent_cutoffs {A ε : ℝ} (hA : 0 < A) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ B : Fin 2 → Observation,
      ∀ y : Fin 2 → ℝ, (∀ j, 1 ≤ y j) → (∀ j, y j ≤ (log N)^A) →
      (∀ j, ‖(B j).mean N (y j)‖ ≤ ε) ∧
      1/(max 1 A)^2 - ε ≤
      ‖joint stepSlope stepShift (fun l => (B l).value (y l)) (fun _ => 1) (Ico N (N+N)) / (N:ℂ) -
        ((2*(N:ℝ)-N:ℝ):ℂ)/(N:ℂ) * cycle 1 (fun _ => 1) *
        (∏ l, (B l).mean N (y l))‖ := by
  filter_upwards [inverse_square_failure hA he] with N h
  obtain ⟨B,hB⟩ := h
  refine ⟨fun j => (B j).trim ((log N)^A), fun y hy hu => ?_⟩
  simp only [fun j => (B j).trim_value (hu j),fun j => (B j).trim_mean N (hu j)]
  exact hB _ ((hy 0).trans (hu 0)) le_rfl

end
end AffineElliott
end
