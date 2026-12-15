module

public import AffineElliott.GridCubes

/-! # Uniform passage to the real cube integral with varying amplitudes -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open OAI.Erdos3 MeasureTheory
open scoped BigOperators

variable {s q : ℕ} {F : ℕ → ℝ → ℂ} {m : ℕ → ℕ}

/-- Sequential interior equicontinuity suffices, since every face of the
cube boundary is null for the joint base and step variables. -/
def RegularUnit (F : ℕ → ℝ → ℂ) :=
  (∀ᶠ i in atTop, UnitAmplitude (F i)) ∧ ∀ x ∈ Set.Ioo (0:ℝ) 1,
    ∀ y : ℕ → ℝ, Tendsto y atTop (𝓝 x) →
      Tendsto (fun i => ‖F i (y i) - F i x‖) atTop (𝓝 0)

theorem regular_const {f : ℝ → ℂ} (hf : UnitAmplitude f)
    (hc : ContinuousOn f (Set.Icc 0 1)) : RegularUnit (fun _ => f) := by
  refine ⟨Eventually.of_forall fun _ => hf,?_⟩
  intro x hx y hy
  apply tendsto_iff_norm_sub_tendsto_zero.mp
  exact (hc x (Set.Ioo_subset_Icc_self hx)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hy, (hy.eventually (isOpen_Ioo.mem_nhds hx)).mono
      fun _ hh => Set.Ioo_subset_Icc_self hh⟩)

theorem regular_one : RegularUnit (fun _ _ => 1) := regular_const constant_unit continuousOn_const

theorem regular_lip {K : ℝ} (hb : ∀ᶠ i in atTop, UnitAmplitude (F i))
    (hl : ∀ᶠ i in atTop, ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      ‖F i x-F i y‖ ≤ K * |x-y|) : RegularUnit F := by
  refine ⟨hb,fun x hx y hy => ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun i => K * |y i - x|) atTop (𝓝 0) by
      simpa using ((hy.sub_const x).abs.const_mul K))
  filter_upwards [hl,hy.eventually (isOpen_Ioo.mem_nhds hx)] with i hi hi'
  exact hi _ (Set.Ioo_subset_Icc_self hi') x (Set.Ioo_subset_Icc_self hx)

theorem RegularUnit.pad_limit (hf : RegularUnit F) {x : ℝ} (hx : x ≠ 0) (hx' : x ≠ 1)
    {y : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun i => ‖unitPad (F i) (y i) - unitPad (F i) x‖) atTop (𝓝 0) := by
  by_cases h : x ∈ Set.Ioo (0:ℝ) 1
  · apply (hf.2 x h y hy).congr'
    filter_upwards [hy.eventually (isOpen_Ioo.mem_nhds h)] with i hi
    rw [unitPad,Set.indicator_of_mem (Set.Ioo_subset_Ico_self hi),
      Set.indicator_of_mem (Set.Ioo_subset_Ico_self h)]
  have ho : x ∈ (Set.Icc (0:ℝ) 1)ᶜ := fun he =>
    h ⟨lt_of_le_of_ne he.1 (Ne.symm hx),lt_of_le_of_ne he.2 hx'⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [hy.eventually (isClosed_Icc.isOpen_compl.mem_nhds ho)] with i hi
  rw [unitPad,Set.indicator_of_notMem (show y i ∉ Set.Ico (0:ℝ) 1 from
      fun e => hi (Set.Ico_subset_Icc_self e)),
    Set.indicator_of_notMem (show x ∉ Set.Ico (0:ℝ) 1 from fun e => ho (Set.Ico_subset_Icc_self e)),
    sub_zero,norm_zero]

theorem cellPoint_limit [NeZero q] (hm : Tendsto m atTop atTop) (r : ZMod q) (x : ℝ) :
    Tendsto (fun i => (cellPoint q (m i) r x : ℝ)/m i) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    ((tendsto_natCast_atTop_atTop.comp hm).const_div_atTop (q:ℝ))
  filter_upwards [hm.eventually_gt_atTop 0] with i hi
  exact cellPoint_close hi r x

theorem sampledTensor_limit [NeZero q] (hf : RegularUnit F) (hm : Tendsto m atTop atTop)
    (r : CubeCoord s → ZMod q) :
    ∀ᵐ x : CubeCoord s → ℝ, Tendsto (fun i => sampledTensor (m i) r (F i) x -
      realTensor (F i) x) atTop (𝓝 0) := by
  filter_upwards [corner_avoid s 0,corner_avoid s 1] with x hx hx'
  let y := fun i => gridScaled (m i) (residuePoint (m i) r x)
  have h : Tendsto y atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun j => cellPoint_limit hm (r j) (x j)
  have hv (ω : Fin s → Bool) : Tendsto (fun i =>
      ‖unitPad (F i) (corner (y i) ω) - unitPad (F i) (corner x ω)‖) atTop (𝓝 0) :=
    hf.pad_limit (hx ω) (hx' ω) ((corner_continuous ω).continuousAt.tendsto.comp h)
  have hs := tendsto_finsetSum univ (fun ω _ => hv ω)
  rw [sum_const_zero] at hs
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hs
  filter_upwards [hf.1] with i hi
  exact tensor_change (fun ω => hi.pad _) (fun ω => hi.pad _)

theorem residue_cube_limit [NeZero q] (hf : RegularUnit F) (hm : Tendsto m atTop atTop)
    (r : CubeCoord s → ZMod q) :
    Tendsto (fun i => (∫ x, sampledTensor (m i) r (F i) x) - realCubeIntegral s (F i))
      atTop (𝓝 0) := by
  let T := fun i (x : CubeCoord s → ℝ) =>
    sampledTensor (m i) r (F i) x - realTensor (F i) x
  let b := (cubeBox s).indicator (fun _ => (1:ℝ))
  have hi : ∀ᶠ i in atTop, Integrable (sampledTensor (m i) r (F i)) ∧
      Integrable (fun x : CubeCoord s → ℝ => realTensor (F i) x) := by
    filter_upwards [hf.1,hm.eventually_gt_atTop 0] with i h h'
    exact ⟨sampledTensor_int h' r _,h.integrable⟩
  have hb : ∀ᶠ i in atTop, ∀ᵐ x, ‖T i x‖ ≤ b x + b x := by
    filter_upwards [hf.1,hm.eventually_ge_atTop q] with i h h'
    have mp := lt_of_lt_of_le (NeZero.pos q) h'
    apply Eventually.of_forall
    intro x
    apply (norm_sub_le _ _).trans
    exact add_le_add (h.dom (fun j => (cellPoint_close mp (r j) (x j)).trans
      ((div_le_one (by positivity : 0 < (m i:ℝ))).mpr (Nat.cast_le.mpr h'))))
      (h.dom (x:=x) (fun _ => by simp))
  have hc := cubeBox_integrable s 1
  have hv := tendsto_integral_filter_of_dominated_convergence (F:=T) (f:=fun _ => 0)
    (fun x => b x + b x) (hi.mono fun _ h => (h.1.sub h.2).aestronglyMeasurable)
    hb (hc.add hc) (sampledTensor_limit hf hm r)
  rw [integral_zero] at hv
  apply hv.congr'
  filter_upwards [hi] with i h
  exact integral_sub h.1 h.2

end
end AffineElliott
end
