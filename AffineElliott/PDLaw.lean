module

public import AffineElliott.Stick
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Independent uniform breaks and the Poisson–Dirichlet probability law -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory ProbabilityTheory

def uniforms : Measure Breaks := Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))

instance uniforms_probability : IsProbabilityMeasure uniforms := by
  unfold uniforms
  infer_instance

/-- The law PD(1), as a Borel probability measure on ℓ¹. -/
def pdLaw : ProbabilityMeasure Profile :=
  ⟨uniforms.map pd, (Measure.isProbabilityMeasure_map_iff pd_measurable.aemeasurable).mpr
    inferInstance⟩

def pdMean (f : Profile → ℝ) : ℝ := ∫ ω, f (pd ω) ∂uniforms

theorem pdMean_eq {f : Profile → ℝ} (hf : Measurable f) :
    pdMean f = ∫ x, f x ∂(pdLaw : Measure Profile) :=
  (integral_map pd_measurable.aemeasurable hf.aestronglyMeasurable).symm

theorem uniforms_indep : iIndepFun (fun i (ω : Breaks) => ω i) uniforms :=
  iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure unitInterval))
    (X := fun _ => id) (fun _ => measurable_id)

@[fun_prop] theorem dropBreak_measurable : Measurable dropBreak :=
  Measurable.of_eval (fun _ => measurable_pi_apply _)

theorem uniforms_shift : uniforms.map dropBreak = uniforms := by
  have h := uniforms_indep.precomp Nat.succ_injective
  have he := h.map_fun_eq_infinitePi_map (fun _ => measurable_pi_apply _)
  change uniforms.map dropBreak = Measure.infinitePi (fun i : ℕ =>
      uniforms.map fun ω => ω (i+1)) at he
  simpa only [uniforms, Measure.infinitePi_map_eval] using he

theorem uniforms_split : uniforms.map (fun ω => (ω 0, dropBreak ω)) =
    (volume : Measure unitInterval).prod uniforms := by
  have hd := uniforms_indep.indepFun_set {0} (Set.Ioi 0) (by simp)
    (fun _ => measurable_pi_apply _)
  have hi : IndepFun (fun ω : Breaks => ω 0) dropBreak uniforms :=
    hd.comp (show Measurable (fun a : ↥({0} : Set ℕ) → unitInterval => a ⟨0,by simp⟩)
      from measurable_pi_apply _ )
      (show Measurable (fun a : ↥(Set.Ioi (0:ℕ)) → unitInterval =>
        (fun i : ℕ => a ⟨i+1,Nat.succ_pos _⟩)) from
        Measurable.of_eval (fun _ => measurable_pi_apply _))
  rw [hi.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
    dropBreak_measurable.aemeasurable, uniforms_shift]
  unfold uniforms
  rw [Measure.infinitePi_map_eval]

theorem uniform_interval (g : ℝ → ℝ) :
    (∫ u : unitInterval, g u) = ∫ u in (0:ℝ)..1, g u := by
  rw [unitInterval.measurePreserving_subtypeVal.integral_comp
      unitInterval.measurableEmbedding_subtypeVal g,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]

/-- The distributional recursion follows from independence, on the actual infinite product. -/
theorem pdMean_rec {f : Profile → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ x, ‖x‖ ≤ 1 → |f x| ≤ C) :
    pdMean f = ∫ u in (0:ℝ)..1, pdMean (f ∘ stick u) := by
  let G : unitInterval × Breaks → ℝ := fun z => f (stick z.1 (pd z.2))
  have hm : Measurable G :=
    hf.comp (stick_continuous.measurable.comp
      ((measurable_subtypeVal.comp measurable_fst).prodMk (pd_measurable.comp measurable_snd)))
  have hi : Integrable G ((volume : Measure unitInterval).prod uniforms) :=
    (integrable_const C).mono' hm.aestronglyMeasurable (Eventually.of_forall fun z =>
      hb _ (stick_norm z.1.property (pd_bound _)))
  calc
    pdMean f = ∫ ω, G (ω 0, dropBreak ω) ∂uniforms := by
      unfold pdMean
      exact integral_congr_ae (Eventually.of_forall fun ω => congrArg f (pd_unfold ω))
    _ = ∫ z, G z ∂(volume.prod uniforms) := by
      rw [← uniforms_split, integral_map (by fun_prop) hm.aestronglyMeasurable]
    _ = ∫ u : unitInterval, pdMean (f ∘ stick u) := integral_prod G hi
    _ = _ := uniform_interval (fun u => pdMean (f ∘ stick u))

def RLip {E : Type} [PseudoMetricSpace E] (K : ℝ) (g : E → ℝ) : Prop :=
  ∀ x y, |g x - g y| ≤ K * dist x y

theorem RLip.cont {E : Type} [PseudoMetricSpace E] {K : ℝ} {g : E → ℝ} (h : RLip K g) :
    Continuous g := by
  apply LipschitzWith.continuous (K := K.toNNReal)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  exact (h x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) dist_nonneg)

variable {K : ℝ} {f : Profile → ℝ}

theorem RLip.ball (hf : RLip K f) (hk : 0 ≤ K) {x : Profile} (hx : ‖x‖ ≤ 1) :
    |f x - f 0| ≤ K := by
  simpa using (hf x 0).trans (mul_le_of_le_one_right hk (by simpa using hx))

theorem RLip.abs_ball (hf : RLip K f) (hk : 0 ≤ K) {x : Profile} (hx : ‖x‖ ≤ 1) :
    |f x| ≤ K + |f 0| :=
  (abs_sub_abs_le_abs_sub (f x) (f 0)).trans (hf.ball hk hx) |> sub_le_iff_le_add.mp

theorem RLip.integrable_pd (hf : RLip K f) (hk : 0 ≤ K) :
    Integrable (fun ω => f (pd ω)) uniforms :=
  (integrable_const (K+|f 0|)).mono' (hf.cont.measurable.comp pd_measurable).aestronglyMeasurable
    (Eventually.of_forall fun ω => hf.abs_ball hk (pd_bound ω))

theorem RLip.pd_bound (hf : RLip K f) (hk : 0 ≤ K) (h0 : f 0 = 0) : |pdMean f| ≤ K := by
  have h := norm_integral_le_of_norm_le_const (μ := uniforms) (f := fun ω => f (pd ω))
    (C := K) (Eventually.of_forall fun ω => by
      simpa [h0] using hf.ball hk (AffineElliott.pd_bound ω))
  simpa [pdMean] using h

theorem RLip.stick_comp (hf : RLip K f) (hk : 0 ≤ K) {u : ℝ} (hu : u ≤ 1) :
    RLip (K*(1-u)) (f ∘ stick u) := fun x y =>
  (hf _ _).trans ((mul_le_mul_of_nonneg_left (stick_contract hu x y) hk).trans_eq
    (mul_assoc _ _ _).symm)

theorem RLip.pd_stick (hf : RLip K f) (hk : 0 ≤ K) :
    RLip (2*K) (fun u : ℝ => pdMean (f ∘ stick u)) := by
  have hi (u : ℝ) : Integrable (fun ω => f (stick u (pd ω))) uniforms := by
    have hh : RLip (K*|1-u|) (f ∘ stick u) := by
      intro x y
      apply (hf _ _).trans
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hk
      apply (insertMass_dist _ _ _ _).trans
      rw [sub_self, abs_zero, zero_add, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        dist_eq_norm]
    exact hh.integrable_pd (by positivity)
  intro u v
  simp only [pdMean, Function.comp_apply, ← integral_sub (hi u) (hi v)]
  have h := norm_integral_le_of_norm_le_const (μ := uniforms)
    (f := fun ω => f (stick u (pd ω)) - f (stick v (pd ω))) (C := 2*K*|u-v|)
    (Eventually.of_forall fun ω => by
      apply (hf _ _).trans
      apply (mul_le_mul_of_nonneg_left (stick_change u v (AffineElliott.pd_bound ω)) hk).trans_eq
      ring)
  simpa [Real.dist_eq] using h

end
end AffineElliott
end
