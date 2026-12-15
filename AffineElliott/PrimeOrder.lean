module

public import AffineElliott.TopOrder
public import AffineElliott.CommonDenominator
public import AffineElliott.FourWindows

/-! # Ordering of the largest primes themselves and the one-coordinate distribution -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory ErdosGRH

variable {k M r : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {I : ℝ → Finset ℕ}

def primeOrdering (a : Fin k → ℕ) (b : Fin k → ℤ) (σ : Equiv.Perm (Fin k)) (n : ℕ) :=
  StrictMono (fun i => plusPrime (lin (a (σ i)) (b (σ i)) n))

theorem ordering_iff (ha : Forms a b) {X : ℝ} (hx : 1 < X)
    {n : ℕ} (hn : formSize a b < n) (σ : Equiv.Perm (Fin k)) :
    commonSystem a b X n ∈ topOrder σ ↔ primeOrdering a b σ n := by
  have he (i j : Fin k) :
      leading (commonSystem a b X n i) < leading (commonSystem a b X n j) ↔
      plusPrime (lin (a i) (b i) n) < plusPrime (lin (a j) (b j) n) := by
    simp only [leading,commonSystem,topMass_primeProfile hx.le
      (zero_lt_one.trans (lin_large ha hn _)), div_lt_div_iff_of_pos_right (log_pos hx),
      log_lt_log_iff (Nat.cast_pos.mpr (plusPrime_pos _)) (Nat.cast_pos.mpr (plusPrime_pos _)),
      Nat.cast_lt]
  exact ⟨fun h i j hij => (he _ _).mp (h hij), fun h i j hij => (he _ _).mpr (h hij)⟩

/-- Strict orderings of P⁺, even after restricting the sampled n to one residue class. -/
theorem prime_ordering (hGRH : DirichletLNonvanishingRightOfHalf) (ha : Forms a b)
    (hr : r < M) (hi : FullIntervals I) (σ : Equiv.Perm (Fin k)) :
    Tendsto (fun X => eventFrequency (primeOrdering a b σ) (dyadClass (I X) M r)) atTop
      (𝓝 (1/k.factorial : ℝ)) := by
  have h := sampleLaw_convergence (common_law hGRH ha hr hi)
    (dyadClass_nonempty hr hi) (topOrder_open σ).measurableSet (topOrder_null σ)
  rw [topOrder_probability] at h
  apply h.congr'
  filter_upwards [hi,eventually_gt_atTop (formSize a b:ℝ),eventually_gt_atTop (1:ℝ)]
    with X hI hx hX
  have he : ((dyadClass (I X) M r).filter (fun n => commonSystem a b X n ∈ topOrder σ)) =
      (dyadClass (I X) M r).filter (primeOrdering a b σ) := by
    refine filter_congr fun n hn => ordering_iff ha hX ?_ σ
    exact_mod_cast hx.trans_le (hI.1 _ (mem_filter.mp hn).1).1
  rw [he]
  rfl

theorem prime_ordering_full (hGRH : DirichletLNonvanishingRightOfHalf) (ha : Forms a b)
    (hi : FullIntervals I) (σ : Equiv.Perm (Fin k)) :
    Tendsto (fun X => eventFrequency (primeOrdering a b σ) (I X)) atTop
      (𝓝 (1/k.factorial : ℝ)) := by
  have he (J : Finset ℕ) : dyadClass J 1 0 = J := by ext; simp [dyadClass,Nat.mod_one]
  simpa only [he] using prime_ordering hGRH ha (show 0 < 1 by decide) hi σ

theorem leading_probability (k : ℕ) (j : Fin k) {θ : ℝ} (hθ : 0 < θ) :
    (jointPD k : Measure (Fin k → SignedProfile)).real {x | leading (x j) ≤ θ} =
    dickman (1/θ) := by
  have he : {x : Fin k → SignedProfile | leading (x j) ≤ θ} =
      Function.eval j ⁻¹' ({x | topMass x ≤ θ} ×ˢ (Set.univ : Set ℝ)) := by
    ext; simp [leading, Function.eval]
  have hm : MeasurableSet {x | topMass x ≤ θ} := measurableSet_le (by fun_prop) measurable_const
  have hp := measurePreserving_eval (fun _ : Fin k => (signedPD : Measure SignedProfile)) j
  rw [he,measureReal_def]
  change ((Measure.pi (fun _ : Fin k => (signedPD : Measure SignedProfile))) _).toReal = _
  rw [hp.measure_preimage (hm.prod MeasurableSet.univ).nullMeasurableSet]
  change ((pdLaw : Measure Profile).prod (fairSign : Measure ℝ)).real _ = _
  rw [measureReal_prod_prod,probReal_univ,mul_one,pd_cdf hθ]

theorem prime_cdf (hGRH : DirichletLNonvanishingRightOfHalf) (ha : Forms a b)
    (hr : r < M) (hi : FullIntervals I) (j : Fin k) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun X => eventFrequency (fun n =>
      let m := lin (a j) (b j) n
      log (plusPrime m) / log m ≤ θ) (dyadClass (I X) M r)) atTop (𝓝 (dickman (1/θ))) := by
  let U := {x : Fin k → SignedProfile | leading (x j) ≤ θ}
  have hu : MeasurableSet U := measurableSet_le (by fun_prop) measurable_const
  have hn : (jointPD k : Measure (Fin k → SignedProfile)) (frontier U) = 0 :=
    measure_mono_null (frontier_le_subset_eq (by fun_prop) continuous_const)
      (Measure.pi_eval_preimage_null (fun _ : Fin k => (signedPD : Measure SignedProfile))
        (i:=j) (leading_null θ))
  have ht := poisson_dirichlet_residue hGRH ha hr hi
  unfold systemLaw at ht
  have h := sampleLaw_convergence (v:=fun _ => signedSystem a b) ht (dyadClass_nonempty hr hi) hu hn
  rw [show (jointPD k : Measure (Fin k → SignedProfile)).real U = _ from
    leading_probability k j hθ] at h
  apply h.congr'
  filter_upwards [hi,eventually_gt_atTop (formSize a b:ℝ)] with X hI hx
  unfold eventFrequency
  congr 3
  refine filter_congr fun n hn => ?_
  have hm := lin_large ha (n:=n) (by exact_mod_cast hx.trans_le (hI.1 _ (mem_filter.mp hn).1).1) j
  change topMass (primeList _) ≤ _ ↔ _
  rw [topMass_primeList (zero_lt_one.trans hm)]

end
end AffineElliott
end
