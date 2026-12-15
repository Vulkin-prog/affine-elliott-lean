module

public import AffineElliott.AuxiliarySamples
public import AffineElliott.FreeMultiplier

/-! # Valuation caps at any real lattice scale -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X Y z : ℕ → ℝ}
    {s : ℕ → Fin k → GeneralSite} {c : ℕ → Fin k → Candidate}
    {w : ℕ → ℕ → ℂ} {W J : ℕ → ℕ} {d : ℕ} {B : ℝ}

theorem mass_small {v : ℕ → ℕ → ℂ} (ht : Tendsto X atTop atTop)
    (hv : ∀ᶠ i in atTop, ∀ n, ‖v i n‖ ≤ 2)
    (h : negligible X (fun i => ∑ n ∈ closedDyad (X i), ‖v i n‖)) : CubeSmall X d v :=
  (uniformSmall_of_mass ht (dyadSize_top.comp ht) hv h (C:=0) (d:=d)).global ht
    (Eventually.of_forall fun _ => le_rfl) le_rfl hv

theorem real_cap (ha : Forms a b) (hM : 0 < M) (hw : ∀ i, Weight M (w i))
    (ht : Tendsto X atTop atTop) (hj : Tendsto J atTop atTop)
    (hq : ∀ᶠ i in atTop, ∀ j, (c i j).q ≤ W i) (s : ℕ → Fin k → GeneralSite) (d : ℕ) :
    CubeSmall X d (fun i n => capRow a b M (W i) (J i) (s i) (c i) (w i) n -
      arithmeticRow a b (W i) (s i) (c i) (w i) n) := by
  apply mass_small ht
  · filter_upwards [hq] with i hi n
    exact (norm_sub_le _ _).trans ((add_le_add ((capRow_weight a b (J i) (s:=s i)
      (hw i) hi).2 n) (arithmeticRow_bound (hw i) a b _ _ _ n)).trans_eq (by norm_num))
  intro ε hε
  filter_upwards [hq,ht.eventually_ge_atTop (formSize a b),ht.eventually_ge_atTop 0,hj.eventually (capCost_small a b hε)]
    with i hi hx hx₀ hc
  rw [Real.norm_of_nonneg (sum_nonneg fun n _ => norm_nonneg _)]
  exact (arithmetic_cap ha hM (hw i) hi hx (closedDyad_inScale
    hx₀) (s i) (J i)).trans (mul_le_mul_of_nonneg_right hc hx₀)

theorem real_arithmetic_band (ha : Forms a b) (hM : 0 < M)
    (hw : ∀ i, Weight M (w i)) (ht : Tendsto X atTop atTop)
    (hW : Tendsto W atTop atTop)
    (hz : ∀ᶠ i in atTop, (W i:ℝ) ≤ z i ∧ ∀ j, (c i j).q ≤ W i)
    (hf : ∀ᶠ i in atTop, z i ≤ splitScale (X i) 1 ∧ ∀ j, ((c i j).q:ℝ) ≤ B) (d : ℕ) :
    CubeSmall X d (fun i n => arithmeticRow a b (z i) (s i) (c i) (w i) n -
      bandProduct (s i) (c i) (W i) (z i) * arithmeticRow a b (W i) (s i) (c i) (w i) n) := by
  have hh := model_switch_rule hM (α:=1) le_rfl (A:=1) le_rfl ht hW
    (c:=fun i => flats (c i)) (by
      filter_upwards [hf,(tendsto_log_atTop.comp ht).eventually_ge_atTop B,
        ht.eventually_ge_atTop 1] with i hi hx hx' j
      refine ⟨?_,?_⟩
      · rw [rpow_one]
        exact (hi.2 j).trans hx
      simpa [flats,Candidate.flat] using (zero_le_one.trans hx'))
    ((hf.and hz).mono fun i hi => ⟨hi.2.1.trans hi.1.1,hi.2.2⟩)
    (fun i => auxSites (s i) (c i) (z i) (X i))
  have hv := hh.separated ha (formGap_spec a b) ht hw
  let U := fun i n => arithmeticRow a b (z i) (s i) (c i) (w i) n -
    bandProduct (s i) (c i) (W i) (z i) * arithmeticRow a b (W i) (s i) (c i) (w i) n
  have he : SeparatedMoments (formGap a b) (fun i => X i) U := by
    intro ι _ _ v hv' e
    apply (hv ι v hv' e).congr
    filter_upwards [hf,hz] with i hi hi'
    have hker (j) :
        siteKernel (auxSites (s i) (c i) (z i) (X i) j) (flats (c i) j) (splitScale (X i) 1) =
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
  exact UniformSmall.global (separated_local_gowers ht (dyadSize_top.comp ht) 0 d hb he) ht
    (Eventually.of_forall fun _ => le_rfl) le_rfl hb

theorem real_arithmetic_cap (ha : Forms a b) (hM : 0 < M)
    (hw : ∀ i, Weight M (w i)) (ht : Tendsto X atTop atTop)
    (hW : Tendsto W atTop atTop) (hJ : Tendsto J atTop atTop)
    (hz : ∀ᶠ i in atTop, (W i:ℝ) ≤ z i ∧ ∀ j, (c i j).q ≤ W i)
    (hf : ∀ᶠ i in atTop, z i ≤ splitScale (X i) 1 ∧ ∀ j, ((c i j).q:ℝ) ≤ B) (d : ℕ) :
    CubeSmall X d (fun i n => arithmeticRow a b (z i) (s i) (c i) (w i) n -
      bandProduct (s i) (c i) (W i) (z i) * capRow a b M (W i) (J i) (s i) (c i) (w i) n) := by
  have h₁ := real_arithmetic_band (s:=s) ha hM hw ht hW hz hf d
  have h₂ := (real_cap (W:=W) (c:=c) ha hM hw ht hJ (hz.mono fun i hi => hi.2) s d).scale
    (u:=fun i => bandProduct (s i) (c i) (W i) (z i)) zero_lt_one
    (Eventually.of_forall fun _ => bandProduct_bound _ _ _ _)
  refine (h₁.sub h₂).congr ht (Eventually.of_forall fun i n _ => ?_)
  ring

end Directions

end
end AffineElliott
end
