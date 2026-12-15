module

public import AffineElliott.AuxiliarySamples

/-! # Maximal arithmetic reduction transferred to Haar moments -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {N W J : ℕ → ℕ}
    {s : ℕ → Fin k → GeneralSite} {c : ℕ → Fin k → Candidate}
    {w : ℕ → ℕ → ℂ} {z : ℕ → ℝ} {d : ℕ}

/-- Transfer any vanishing criterion on integer samples to the
corresponding limit with unbounded conductor. -/
theorem arithmetic_escape (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hw : ∀ i, Weight M (w i))
    (hq : ∀ᶠ i in atTop, ∀ j, ((c i j).q:ℝ) ≤ z i) (hes : conductorsEscape c)
    (s : ℕ → Fin k → GeneralSite) {L : ℕ → ℝ} {S : ℕ → ℕ → ℝ}
    (hS : ∀ᶠ i in atTop, Tendsto (S i) atTop (𝓝 (L i)))
    (hv : ∀ N : ℕ → ℕ, Tendsto N atTop atTop →
      sampleSmall N d (fun i => arithmeticRow a b (z i) (s i) (c i) (w i)) →
      Tendsto (fun i => S i (N i)) atTop (𝓝 0)) :
    Tendsto L atTop (𝓝 0) := by
  have hf : ∀ᶠ i in atTop, ∀ᶠ n in atTop, FitsSample (s i) (c i) (z i) n :=
    hq.mono fun _ hi => aux_fit hi _
  obtain ⟨N,hn,he⟩ := choose_samples ((hf.and (sample_diagonal hS)).mono fun _ h => h.1.and h.2)
  have h₁ := hv N hn (sample_escape hGRH ha hM hw hn hes (he.mono fun _ h => h.1) d)
  have h₂ := sample_error (f:=fun i => S i (N i)) (g:=L) (he.mono fun _ h => h.2)
  simpa only [sub_sub_cancel,sub_zero] using h₁.sub h₂

theorem haar_escape (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hw : ∀ i, Weight M (w i))
    (hq : ∀ᶠ i in atTop, ∀ j, ((c i j).q:ℝ) ≤ z i) (hes : conductorsEscape c)
    (s : ℕ → Fin k → GeneralSite) (d : ℕ) :
    Tendsto (fun i => haarMoment d a b M (z i) (s i) (c i) (w i)) atTop (𝓝 0) := by
  apply arithmetic_escape hGRH ha hM hw hq hes s (d:=d)
    (S:=fun i => sampleMoment (d+1) (arithmeticRow a b (z i) (s i) (c i) (w i)))
    (hq.mono fun i hi => (haar_limits ha hM (hw i) hi (s i) d).2)
  intro N hn h
  unfold sampleSmall at h
  simpa only [sampleMoment,zero_pow (by positivity : 2^(d+1) ≠ (0:ℕ))] using h.pow (2^(d+1))

/-- Compare the values of a statistic on the exact arithmetic row and
on a capped row scaled by the product of the individual band means. -/
theorem arithmetic_tail (ha : Forms a b) (hM : 0 < M) (hw : ∀ i, Weight M (w i))
    (hW : Tendsto W atTop atTop) (hJ : Tendsto J atTop atTop)
    (hz : ∀ᶠ i in atTop, (W i:ℝ) ≤ z i ∧ ∀ j, (c i j).q ≤ W i)
    (s : ℕ → Fin k → GeneralSite) {L R : ℕ → ℝ} {S T : ℕ → ℕ → ℝ}
    (hS : ∀ᶠ i in atTop, Tendsto (S i) atTop (𝓝 (L i)))
    (hT : ∀ᶠ i in atTop, Tendsto (T i) atTop (𝓝 (R i)))
    (hv : ∀ N : ℕ → ℕ, Tendsto N atTop atTop →
      sampleSmall N d (fun i n => arithmeticRow a b (z i) (s i) (c i) (w i) n -
        bandProduct (s i) (c i) (W i) (z i) * capRow a b M (W i) (J i) (s i) (c i) (w i) n) →
      Tendsto (fun i => S i (N i)-T i (N i)) atTop (𝓝 0)) :
    Tendsto (fun i => L i-R i) atTop (𝓝 0) := by
  have hf : ∀ᶠ i in atTop, ∀ᶠ n in atTop, FitsSample (s i) (c i) (z i) n :=
    hz.mono fun _ hi => aux_fit (fun j => (Nat.cast_le.mpr (hi.2 j)).trans hi.1) _
  have hd := sample_diagonal (p:=fun i n => S i n - T i n) (v:=fun i => L i - R i)
    ((hS.and hT).mono fun _ h => h.1.sub h.2)
  obtain ⟨N,hn,he⟩ := choose_samples ((hf.and hd).mono fun _ h => h.1.and h.2)
  have h₁ := hv N hn (sample_arithmetic_cap ha hM hw hn hW hJ hz (he.mono fun _ h => h.1) d)
  have h₂ := sample_error (f:=fun i => S i (N i)-T i (N i)) (g:=fun i => L i - R i)
    (he.mono fun _ h => h.2)
  simpa only [sub_sub_cancel,sub_zero] using h₁.sub h₂

def cappedMoment (d : ℕ) (a : Fin k → ℕ) (b : Fin k → ℤ) (M W J : ℕ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) :=
  residueMoment (d+1) (capModulus M W J) (capRow a b M W J s c w)

/-- The cutoffs may diverge independently. No relation between the
period of the cap and the original sample size is needed. -/
theorem haar_tail (ha : Forms a b) (hM : 0 < M) (hw : ∀ i, Weight M (w i))
    (hW : Tendsto W atTop atTop) (hJ : Tendsto J atTop atTop)
    (hz : ∀ᶠ i in atTop, (W i:ℝ) ≤ z i ∧ ∀ j, (c i j).q ≤ W i)
    (s : ℕ → Fin k → GeneralSite) (d : ℕ) :
    Tendsto (fun i => haarMoment d a b M (z i) (s i) (c i) (w i) -
      ‖bandProduct (s i) (c i) (W i) (z i)‖^(2^(d+1)) *
      cappedMoment d a b M (W i) (J i) (s i) (c i) (w i)) atTop (𝓝 0) := by
  let u := fun i => arithmeticRow a b (z i) (s i) (c i) (w i)
  let V := fun i => capRow a b M (W i) (J i) (s i) (c i) (w i)
  let B := fun i => bandProduct (s i) (c i) (W i) (z i)
  let v := fun i n => B i * V i n
  apply arithmetic_tail ha hM hw hW hJ hz s (d:=d) (S:=fun i => sampleMoment (d+1) (u i))
    (T:=fun i => sampleMoment (d+1) (v i))
  · exact hz.mono fun i hi => (haar_limits ha hM (hw i)
      (fun j => (Nat.cast_le.mpr (hi.2 j)).trans hi.1) (s i) d).2
  · filter_upwards [hz] with i hi
    have hp := sample_periodic (capModulus_pos hM (W i) (J i))
      (capRow_weight a b (J i) (s:=s i) (hw i) hi.2) d
    have he : sampleMoment (d+1) (v i) = fun n => ‖B i‖^(2^(d+1)) * sampleMoment (d+1) (V i) n :=
      funext fun n => sample_scale _ (Nat.succ_pos d) _ _ n
    rw [he]
    exact hp.const_mul _
  intro N _ h
  exact sample_stable (u:=u) (v:=v)
    (Eventually.of_forall fun i => arithmeticRow_bound (hw i) _ _ _ _ _)
    (hz.mono fun i hi n => by
      rw [show v i n = B i * V i n from rfl,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (bandProduct_bound _ _ _ _)).trans
        ((capRow_weight a b (J i) (s:=s i) (hw i) hi.2).2 n)) h

def haarCoefficient (d : ℕ) (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (Y α : ℝ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) :=
  ‖ampProduct Y α s c‖^(2^(d+1)) * haarMoment d a b M (splitScale Y α) s c w

variable {X : ℕ → ℝ} {α : ℝ}

theorem coefficient_tail (ha : Forms a b) (hM : 0 < M) (hw : ∀ i, Weight M (w i))
    (hW : Tendsto W atTop atTop) (hJ : Tendsto J atTop atTop)
    (hz : ∀ᶠ i in atTop, (W i:ℝ) ≤ splitScale (X i) α ∧ ∀ j, (c i j).q ≤ W i)
    (hs : ∀ᶠ i in atTop, ‖ampProduct (X i) α (s i) (c i)‖ ≤ 1) (d : ℕ) :
    Tendsto (fun i => haarCoefficient d a b M (X i) α (s i) (c i) (w i) -
      ‖capAmplitude (X i) α (W i) (s i) (c i)‖^(2^(d+1)) *
      cappedMoment d a b M (W i) (J i) (s i) (c i) (w i)) atTop (𝓝 0) := by
  have hb := hs.mono fun i hi => show ‖‖ampProduct (X i) α (s i) (c i)‖^(2^(d+1))‖ ≤ 1 by
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (norm_nonneg _) hi
  simpa only [haarCoefficient,capAmplitude,norm_mul,mul_pow,mul_assoc,mul_sub,bandProduct] using
    disk_mul_zero hb (haar_tail ha hM hw hW hJ hz s d)

end
end AffineElliott
end
