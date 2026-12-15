module

public import AffineElliott.FlatSites

/-! # Sampling arithmetic cubes at a second, freely chosen scale -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {N W J : ℕ → ℕ}
    {s : ℕ → Fin k → GeneralSite} {c : ℕ → Fin k → Candidate}
    {w : ℕ → ℕ → ℂ} {z : ℕ → ℝ} {d : ℕ}

theorem sampleSmall.scale {v : ℕ → ℕ → ℂ} {μ : ℕ → ℂ} (h : sampleSmall N d v)
    (hc : ∀ᶠ i in atTop, ‖μ i‖ ≤ 1) :
    sampleSmall N d (fun i n => μ i * v i n) := by
  unfold sampleSmall globalGowers
  simp_rw [blockGowers_scale]
  exact disk_mul_zero (hc.mono fun _ hi => by rw [norm_norm]; exact hi) h

theorem sampleSmall.combine {u v t : ℕ → ℕ → ℂ}
    (h : sampleSmall N d (fun i n => u i n - v i n))
    (h' : sampleSmall N d (fun i n => t i n - v i n)) :
    sampleSmall N d (fun i n => u i n - t i n) := by
  have hs := h'.scale (μ:=fun _ => -1) (Eventually.of_forall fun _ => by simp)
  simp only [neg_one_mul,neg_sub] at hs
  unfold sampleSmall globalGowers at *
  have he := h.add hs
  rw [add_zero] at he
  apply squeeze_zero (fun _ => blockGowers_nonneg _ _ _ _) _ he
  intro i
  simpa only [sub_add_sub_cancel] using blockGowers_add d
    (fun n => u i n - v i n) (fun n => v i n - t i n) ⌈(N i:ℝ)⌉₊ (dyadSize (N i))

def FitsSample (s : Fin k → GeneralSite) (c : Fin k → Candidate) (z : ℝ) (N : ℕ) :=
  z ≤ splitScale N 1 ∧ (∀ j, (auxSites s c z N j).admissible N 1) ∧
  (∀ j, (flats c j).matchesSite (auxSites s c z N j) N 1 (fitCost 1/4))

theorem sample_escape (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hw : ∀ i, Weight M (w i))
    (hn : Tendsto N atTop atTop) (hes : conductorsEscape c)
    (hf : ∀ᶠ i in atTop, FitsSample (s i) (c i) (z i) (N i)) (d : ℕ) :
    sampleSmall N d (fun i => arithmeticRow a b (z i) (s i) (c i) (w i)) := by
  have ht : Tendsto (fun i => (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have he := local_escape hGRH ha hM one_pos le_rfl le_rfl ht (dyadSize_top.comp ht)
    (s:=fun i => auxSites (s i) (c i) (z i) (N i)) (c:=fun i => flats (c i)) hw
    (hf.mono fun i hi => hi.2.1) (hf.mono fun i hi => hi.2.2) hes 0 d
  simp only [aux_marked] at he
  exact sample_of_uniform hn (Eventually.of_forall fun i n =>
    (arithmeticRow_bound (hw i) _ _ _ _ _ n).trans (by norm_num)) he

theorem sample_arithmetic_band (ha : Forms a b) (hM : 0 < M)
    (hw : ∀ i, Weight M (w i)) (hn : Tendsto N atTop atTop)
    (hW : Tendsto W atTop atTop)
    (hz : ∀ᶠ i in atTop, (W i:ℝ) ≤ z i ∧ ∀ j, (c i j).q ≤ W i)
    (hf : ∀ᶠ i in atTop, FitsSample (s i) (c i) (z i) (N i)) (d : ℕ) :
    sampleSmall N d (fun i n => arithmeticRow a b (z i) (s i) (c i) (w i) n -
      bandProduct (s i) (c i) (W i) (z i) * arithmeticRow a b (W i) (s i) (c i) (w i) n) := by
  have ht : Tendsto (fun i => (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hh := model_switch_rule hM (α:=1) le_rfl (A:=1) le_rfl ht hW
    (c:=fun i => flats (c i)) (hf.mono fun i hi j => (hi.2.2 j).1)
    ((hf.and hz).mono fun i hi => ⟨hi.2.1.trans hi.1.1,hi.2.2⟩)
    (fun i => auxSites (s i) (c i) (z i) (N i))
  have hv := hh.separated ha (formGap_spec a b) ht hw
  let U := fun i n => arithmeticRow a b (z i) (s i) (c i) (w i) n -
    bandProduct (s i) (c i) (W i) (z i) * arithmeticRow a b (W i) (s i) (c i) (w i) n
  have he : SeparatedMoments (formGap a b) (fun i => (N i:ℝ)) U := by
    intro ι _ _ v hv' e
    apply (hv ι v hv' e).congr
    filter_upwards [hf,hz] with i hi hi'
    have hker (j) :
        siteKernel (auxSites (s i) (c i) (z i) (N i) j) (flats (c i) j) (splitScale (N i) 1) =
        positivePart ((s i j).finitePart (c i j) (z i)) := by
      rw [auxSites,flats,flat_kernel,min_eq_left hi.1]
    unfold rowDifference
    simp only [hker,aux_reduced hi'.1 hi.1,U,arithmeticRow]
  have hb : ∀ᶠ i in atTop, ∀ n, ‖U i n‖ ≤ 2 := by
    refine Eventually.of_forall fun i n => (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add (arithmeticRow_bound (hw i) a b _ _ _ _)
      ((mul_le_of_le_one_left (norm_nonneg _) (bandProduct_bound _ _ _ _)).trans
        (arithmeticRow_bound (hw i) a b _ _ _ _))).trans_eq ?_
    norm_num
  exact sample_of_uniform hn hb (separated_local_gowers ht (dyadSize_top.comp ht) 0 d hb he)

theorem sample_arithmetic_cap (ha : Forms a b) (hM : 0 < M)
    (hw : ∀ i, Weight M (w i)) (hn : Tendsto N atTop atTop)
    (hW : Tendsto W atTop atTop) (hJ : Tendsto J atTop atTop)
    (hz : ∀ᶠ i in atTop, (W i:ℝ) ≤ z i ∧ ∀ j, (c i j).q ≤ W i)
    (hf : ∀ᶠ i in atTop, FitsSample (s i) (c i) (z i) (N i)) (d : ℕ) :
    sampleSmall N d (fun i n => arithmeticRow a b (z i) (s i) (c i) (w i) n -
      bandProduct (s i) (c i) (W i) (z i) * capRow a b M (W i) (J i) (s i) (c i) (w i) n) := by
  apply (sample_arithmetic_band ha hM hw hn hW hz hf d).combine
  simp_rw [← mul_sub]
  exact (sample_cap ha hM hw hn hJ (hz.mono fun i hi => hi.2) s d).scale
    (Eventually.of_forall fun _ => bandProduct_bound _ _ _ _)

end
end AffineElliott
end
