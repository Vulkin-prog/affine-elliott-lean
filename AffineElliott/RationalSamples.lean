module

public import AffineElliott.PolynomialFactor

/-! # Uniform approximation for all rational tests at once -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- The sample length is allowed to depend on the test. Hence no
bound on the period of the rational test enters this interchange. -/
theorem uniform_sample_sup {ι : Type*} [Nonempty ι]
    {A : ℕ → ι → ℂ} {P : ℕ → ℕ → ι → ℂ} {V : ℕ → ι → ℂ}
    (hA : ∀ j r, ‖A j r‖ ≤ 1)
    (hP : ∀ j r, Tendsto (fun n => P j n r) atTop (𝓝 (A j r)))
    (h : ∀ {J N : ℕ → ℕ}, Tendsto J atTop atTop → Tendsto N atTop atTop →
      ∀ R : ℕ → ι, Tendsto (fun i => P (J i) (N i) (R i) - V (N i) (R i)) atTop (𝓝 0)) :
    (∀ r, Tendsto (fun j => A j r) atTop (𝓝 (limUnder atTop (fun j => A j r))) ∧
      Tendsto (fun n => V n r) atTop (𝓝 (limUnder atTop (fun j => A j r)))) ∧
    Tendsto (fun j => ⨆ r, ‖A j r‖) atTop
      (𝓝 (⨆ r, ‖limUnder atTop (fun j => A j r)‖)) := by
  let B := fun r => limUnder atTop fun j => A j r
  have hh (r : ι) : Tendsto (fun j => A j r) atTop (𝓝 (B r)) ∧
      Tendsto (fun n => V n r) atTop (𝓝 (B r)) := by
    apply sample_limits (p:=fun j n => P j n r) (fun j => hP j r)
    intro J N hJ hN
    simp only [dist_eq_norm]
    exact tendsto_zero_iff_norm_tendsto_zero.mp (h hJ hN (fun _ => r))
  refine ⟨hh,?_⟩
  have hB (r : ι) : ‖B r‖ ≤ 1 :=
    le_of_tendsto (hh r).1.norm (Eventually.of_forall fun j => hA j r)
  have uniform (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ j in atTop, ∀ r, ‖A j r - B r‖ ≤ δ := by
    by_contra hn
    obtain ⟨J,hJ,hj⟩ := counterseq hn
    push Not at hj
    choose R hR using hj
    have ht := sample_diagonal (p:=fun i n => P (J i) n (R i) - V n (R i))
      (v:=fun i => A (J i) (R i) - B (R i))
      (Eventually.of_forall fun i => (hP _ _).sub (hh _).2)
    obtain ⟨N,hN,he⟩ := choose_samples ht
    have he' := sample_error (f:=fun i => P (J i) (N i) (R i) - V (N i) (R i))
      (g:=fun i => A (J i) (R i) - B (R i)) he
    have hu := (h hJ hN R).sub he'
    simp only [sub_sub_cancel,sub_zero] at hu
    obtain ⟨i,hi⟩ := ((tendsto_zero_iff_norm_tendsto_zero.mp hu).eventually
      (gt_mem_nhds hδ)).exists
    exact hi.not_ge (hR i).le
  have bounded {g : ι → ℂ} (hg : ∀ r, ‖g r‖ ≤ 1) : BddAbove (Set.range fun r => ‖g r‖) :=
    ⟨1,by rintro _ ⟨r,rfl⟩; exact hg r⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [uniform _ (half_pos hε)] with j hj
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [abs_sub_le_iff,sub_le_iff_le_add,sub_le_iff_le_add]
  constructor
  · apply ciSup_le
    intro r
    exact (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans (hj r))).trans
      (add_le_add le_rfl (le_ciSup (bounded hB) r))
  apply ciSup_le
  intro r
  have e := hj r
  rw [norm_sub_rev] at e
  exact (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans e)).trans
    (add_le_add le_rfl (le_ciSup (bounded (hA j)) r))

variable {q d : ℕ} {N : ℕ → ℕ} {u v : ℕ → ℕ → ℂ} {U : ℕ → ℂ}

def sampleAvg (f : ℕ → ℂ) (n : ℕ) :=
  blockAvg f ⌈(n:ℝ)⌉₊ (dyadSize (n:ℝ))

theorem sampleAvg_periodic (hq : 0 < q) (hu : Weight q U) :
    Tendsto (sampleAvg U) atTop (𝓝 (cycle q U)) := by
  have h := grid_average (U:=fun _ => U) hq (Eventually.of_forall fun _ => hu)
    (dyadSize_top.comp (tendsto_natCast_atTop_atTop (R:=ℝ))) regular_one (fun n => ⌈(n:ℝ)⌉₊)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  simpa [sampleAvg,blockAvg_range,gridAvg,unitIntegral,Function.comp_def] using h

theorem samples_close (hn : Tendsto N atTop atTop)
    (he : sampleSmall N d (fun i n => u i n - v i n)) (R : ℕ → RationalTest d) :
    Tendsto (fun i => sampleAvg ((R i).row (u i)) (N i) -
      sampleAvg ((R i).row (v i)) (N i)) atTop (𝓝 0) ∧
    Tendsto (fun i => sampleMax d (u i) (N i) - sampleMax d (v i) (N i)) atTop (𝓝 0) := by
  have hh : Tendsto (fun i => 3 * globalGowers (d+1) (fun n => u i n - v i n) (N i))
      atTop (𝓝 0) := by
    unfold sampleSmall at he
    simpa only [mul_zero] using he.const_mul 3
  have hlarge := (tendsto_natCast_atTop_atTop.comp hn).eventually_ge_atTop (4:ℝ)
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [hlarge] with i hi
    rw [sampleAvg,sampleAvg,RationalTest.row,RationalTest.row,← blockAvg_sub]
    exact block_eval_control (dyadSize_pos hi) (R i).real _ _
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [hlarge] with i hi
  rw [Real.norm_eq_abs]
  exact blockMax_change (dyadSize_pos hi) _ _ _ _

theorem sampleMax_close (hn : Tendsto N atTop atTop)
    (he : sampleSmall N d (fun i n => u i n - v i n)) :
    Tendsto (fun i => sampleMax d (u i) (N i) - sampleMax d (v i) (N i)) atTop (𝓝 0) :=
  (samples_close hn he (fun _ => default)).2

theorem sampleMax_small (hn : Tendsto N atTop atTop) (he : sampleSmall N d u) :
    Tendsto (fun i => sampleMax d (u i) (N i)) atTop (𝓝 0) := by
  have hh : Tendsto (fun i => 3 * globalGowers (d+1) (u i) (N i)) atTop (𝓝 0) := by
    unfold sampleSmall at he
    simpa only [mul_zero] using he.const_mul 3
  refine squeeze_zero' (Eventually.of_forall fun _ => blockMax_nonneg _ _ _ _) ?_ hh
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hn).eventually_ge_atTop (4:ℝ)] with i hi
  exact blockMax_control (dyadSize_pos hi) _ _ _

end
end AffineElliott
end
