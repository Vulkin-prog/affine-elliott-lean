module

public import AffineElliott.ListTruncation
public import AffineElliott.Separate

/-! # Signed probes of the rough part and their one-site limits -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {X : ℝ} {A : Probe SignedProfile}

def profileObservation (A : Probe SignedProfile) (X : ℝ) : Observation where
  test d b := A.test (primeProfile X d, signReal b)
  bound _ _ _ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact A.abs _

def signedList (n : ℕ) : SignedProfile := (primeList n,signReal (signBit n))

theorem signedList_liou {n : ℕ} (hn : 0 < n) : ((signedList n).2:ℂ) = liou n := by
  rcases liou_sign hn with h|h <;> norm_num [signedList, signReal, signBit, h]

theorem observation_test (A : Probe SignedProfile) (X : ℝ) {n : ℕ} (hn : 0 < n) :
    (profileObservation A X).value (listCut X) n =
      A.test (reducedProfile X n,signReal (signBit n)) := by
  simp [Observation.value, positivePart, hn.ne', profileObservation, reducedProfile]

theorem observation_error (A : Probe SignedProfile) (X : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖(A.test (signedList n) : ℂ) - (profileObservation A X).value (listCut X) n‖ ≤
      A.K * dist (primeList n) (reducedProfile X n) := by
  rw [observation_test _ _ hn, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simpa [signedList, Prod.dist_eq, max_eq_left dist_nonneg] using
    A.lip (signedList n) (reducedProfile X n, signReal (signBit n))

theorem reduced_probe_mean (hX : 1 ≤ X) (A : Probe SignedProfile) :
    (profileObservation A X).mean X (listCut X) =
    ((↑((⌊X⌋₊:ℝ)/X * prefixR X (fun n => fairTest A (reducedProfile X n))) : ℂ)) := by
  have hh := prefixR_clear hX (fun n => fairTest A (reducedProfile X n))
  rw [div_mul_eq_mul_div, hh]
  simp only [Observation.mean, profileObservation, fairTest, reducedProfile, ← sum_div,
    Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_ofNat]
  ring

theorem reduced_probe_error (hX : 1 < X) (A : Probe SignedProfile) :
    dist (listMean X (fairTest A)) (prefixR X (fun n => fairTest A (reducedProfile X n))) ≤
      4*A.K / √(log X) := by
  have hx := log_pos hX
  have hp : (0:ℝ) < ⌊X⌋₊ := Nat.cast_pos.mpr (Nat.floor_pos.mpr hX.le)
  rw [Real.dist_eq, listMean, prefixR, prefixR, ← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp,
    ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, A.K * dist (primeProfile X n) (reducedProfile X n) :=
      sum_le_sum fun n _ => fairTest_lip A _ _
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (drop_total hX _) A.nonneg).trans_eq (by ring)

theorem observation_limit (A : Probe SignedProfile) :
    Tendsto (fun X => (profileObservation A X).mean X (listCut X)) atTop
      (𝓝 (pdMean (fairTest A) : ℂ)) := by
  have hm : Tendsto (fun X => prefixR X (fun n => fairTest A (reducedProfile X n))) atTop
      (𝓝 (pdMean (fairTest A))) := by
    apply (billingsley A.nonneg (fairTest_lip A)).congr_dist
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (tendsto_const_nhds.div_atTop (a:=4*A.K) (tendsto_sqrt_atTop.comp tendsto_log_atTop))
    filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX
    exact reduced_probe_error hX A
  have h : Tendsto (fun X : ℝ => (⌊X⌋₊:ℝ) / X) atTop (𝓝 1) := tendsto_nat_floor_div_atTop
  have ht := h.mul hm
  rw [one_mul] at ht
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).congr'
    ((eventually_ge_atTop (1:ℝ)).mono fun _ hX => (reduced_probe_mean hX A).symm)

end
end AffineElliott
end
