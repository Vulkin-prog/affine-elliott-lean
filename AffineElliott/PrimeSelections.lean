module

public import AffineElliott.SignEvents
public import AffineElliott.LargestFactor
public import AffineElliott.JointBillingsley

/-! # Exact limiting probabilities for largest prime thresholds and prescribed signs -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory ErdosGRH

variable {k M r : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {I : ℝ → Finset ℕ}

def selectionSet (θ : Fin k → ℝ) (σ : Fin k → Bool) :=
  Set.univ.pi fun j => selectedSite (θ j) (σ j)

theorem selection_open (θ : Fin k → ℝ) (σ : Fin k → Bool) : IsOpen (selectionSet θ σ) :=
  isOpen_set_pi Set.finite_univ (fun _ _ => (largeEvent_open _).prod (signHalf_open _))

theorem selection_null (θ : Fin k → ℝ) (σ : Fin k → Bool) :
    (jointPD k : Measure (Fin k → SignedProfile)) (frontier (selectionSet θ σ)) = 0 := by
  let U (j : Fin k) := (fun x : Fin k → SignedProfile => x j) ⁻¹' selectedSite (θ j) (σ j)
  have he : selectionSet θ σ = {x | ∀ j, x ∈ U j} := Set.ext (fun _ => Set.mem_univ_pi)
  rw [he]
  refine nullBoundary_all fun i => measure_mono_null
    ((continuous_apply i).frontier_preimage_subset _) ?_
  exact Measure.pi_eval_preimage_null (fun _ : Fin k => (signedPD : Measure SignedProfile))
    (i := i) (selectedSite_null _ _)

theorem selection_prob (θ : Fin k → ℝ) (σ : Fin k → Bool) :
    (jointPD k : Measure (Fin k → SignedProfile)).real (selectionSet θ σ) =
      (∏ j, largeProbability (θ j)) / 2^k := by
  change ((Measure.pi (fun _ : Fin k => (signedPD : Measure SignedProfile)))
    (Set.univ.pi fun j => selectedSite (θ j) (σ j))).toReal = _
  rw [Measure.pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def, selectedSite_prob, prod_div_distrib, prod_const, card_univ,
    Fintype.card_fin]

theorem sampleLaw_convergence {Z : Type} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {v : ℝ → ℕ → Z} {z : Z} {ν : ProbabilityMeasure Z}
    (ht : Tendsto (fun X => sampleLaw (I X) (v X) z) atTop (𝓝 ν))
    (hi : ∀ᶠ X in atTop, (I X).Nonempty) {U : Set Z}
    (hu : MeasurableSet U) (hn : (ν : Measure Z) (frontier U) = 0) :
    Tendsto (fun X => (((I X).filter fun n => v X n ∈ U).card:ℝ) / (I X).card)
      atTop (𝓝 ((ν : Measure Z).real U)) := by
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht hn
  apply ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h).congr'
  exact hi.mono fun X hX => sampleLaw_event hX _ _ hu

def primeSelection (a : Fin k → ℕ) (b : Fin k → ℤ) (θ : Fin k → ℝ) (σ : Fin k → Bool)
    (n : ℕ) := ∀ j,
    let m := lin (a j) (b j) n
    (m:ℝ)^(θ j) < plusPrime m ∧ liou m = (signReal (σ j):ℂ)

theorem lin_large (ha : Forms a b) {n : ℕ} (hn : formSize a b < n) (j : Fin k) :
    1 < lin (a j) (b j) n := by
  have h := formSize_le a b j
  have h' := Nat.le_mul_of_pos_left n (ha.2.1 j)
  unfold lin
  rw [← Nat.cast_mul]
  omega

theorem selectedSite_iff {n : ℕ} (hn : 1 < n) (θ : ℝ) (σ : Bool) :
    signedList n ∈ selectedSite θ σ ↔ (n:ℝ)^θ < plusPrime n ∧ liou n = (signReal σ:ℂ) := by
  change (θ < topMass (primeList n) ∧ signReal (signBit n) ∈ signHalf σ) ↔ _
  rw [plusPrime_threshold hn, signHalf_match, ← signedList_liou (zero_lt_one.trans hn)]
  have h : Function.Injective signReal := by
    intro x y h
    cases x <;> cases y <;> norm_num [signReal] at *
  rw [Complex.ofReal_inj]
  exact and_congr_right fun _ => h.eq_iff.symm

theorem selection_iff (ha : Forms a b) {n : ℕ} (hn : formSize a b < n)
    (θ : Fin k → ℝ) (σ : Fin k → Bool) :
    signedSystem a b n ∈ selectionSet θ σ ↔ primeSelection a b θ σ n := by
  rw [selectionSet, Set.mem_univ_pi]
  exact forall_congr' fun j => selectedSite_iff (lin_large ha hn j) _ _

/-- Simultaneous intrinsic thresholds and sign prescriptions, in any fixed residue class.
A zero threshold places no restriction on the largest prime for all sufficiently large inputs. -/
theorem selection_density (hGRH : DirichletLNonvanishingRightOfHalf) (ha : Forms a b)
    (hr : r < M) (hi : FullIntervals I) (θ : Fin k → ℝ) (σ : Fin k → Bool) :
    Tendsto (fun X => (((dyadClass (I X) M r).filter (primeSelection a b θ σ)).card:ℝ) /
      (dyadClass (I X) M r).card) atTop (𝓝 ((∏ j, largeProbability (θ j)) / 2^k)) := by
  have ht := poisson_dirichlet_residue hGRH ha hr hi
  unfold systemLaw at ht
  have hs := sampleLaw_convergence (v:=fun _ => signedSystem a b) ht (dyadClass_nonempty hr hi)
    (selection_open θ σ).measurableSet (selection_null θ σ)
  rw [selection_prob] at hs
  apply hs.congr'
  filter_upwards [hi, eventually_gt_atTop (formSize a b:ℝ)] with X hI hx
  have he : ((dyadClass (I X) M r).filter
      (fun n => signedSystem a b n ∈ selectionSet θ σ)) =
      (dyadClass (I X) M r).filter (primeSelection a b θ σ) := by
    refine filter_congr fun n hn => selection_iff ha ?_ _ _
    exact_mod_cast hx.trans_le (hI.1 n (mem_filter.mp hn).1).1
  rw [he]

end
end AffineElliott
end
