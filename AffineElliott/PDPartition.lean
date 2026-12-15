module

public import AffineElliott.PDLaw
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The finite rearrangements and conservation of total mass under PD(1) -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory

def pieces : ℕ → Breaks → List ℝ
  | 0, _ => []
  | d+1, ω => (ω 0 : ℝ) :: (pieces d (dropBreak ω)).map (fun t => (1-(ω 0:ℝ))*t)

@[simp] theorem pieces_length (d : ℕ) (ω : Breaks) : (pieces d ω).length = d := by
  induction d generalizing ω <;> simp_all [pieces]

/-- The actual unranked lengths are Uᵢ ∏_{j<i} (1−Uⱼ). -/
theorem pieces_entry {i d : ℕ} (hi : i < d) (ω : Breaks) :
    (pieces d ω)[i]'(by simpa) = (ω i : ℝ) * ∏ j ∈ range i, (1-(ω j:ℝ)) := by
  induction d generalizing i ω with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero => simp [pieces]
    | succ i =>
      simp only [pieces, List.getElem_cons_succ, List.getElem_map, ih (Nat.lt_of_succ_lt_succ hi)]
      rw [prod_range_succ']
      simp only [dropBreak]
      ring

theorem pieces_nonneg (d : ℕ) (ω : Breaks) : ∀ x ∈ pieces d ω, 0 ≤ x := by
  induction d generalizing ω with
  | zero => simp [pieces]
  | succ d ih =>
    rw [pieces, List.forall_mem_cons]
    refine ⟨(ω 0).property.1, ?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (sub_nonneg.mpr (ω 0).property.2) (ih _ _ hy)

theorem sticks_ranked (d : ℕ) (ω : Breaks) : sticks d ω = ranked (pieces d ω) := by
  induction d generalizing ω with
  | zero => simp [sticks, pieces]
  | succ d ih =>
    have hn := pieces_nonneg (d+1) ω
    rw [pieces, List.forall_mem_cons] at hn
    rw [sticks, stick, pieces, ranked_cons hn.1 hn.2,
      ranked_smul (pieces_nonneg _ _) (sub_nonneg.mpr (ω 0).property.2), ih]

theorem ranked_pieces_tendsto (ω : Breaks) :
    Tendsto (fun d => ranked (pieces d ω)) atTop (𝓝 (pd ω)) := by
  simp_rw [← sticks_ranked]
  exact sticks_tendsto ω

theorem sticks_mass (u : unitInterval) (d : ℕ) (ω : Breaks) :
    ‖stick u (sticks d ω)‖ = (u:ℝ) + (1-u:ℝ)*‖sticks d ω‖ := by
  let v : Breaks := fun i => Nat.casesOn i u ω
  have h : dropBreak v = ω := rfl
  have h' : v 0 = u := rfl
  have e : stick u (sticks d ω) = sticks (d+1) v := by rw [sticks, h, h']
  rw [e, sticks_ranked, ranked_norm (pieces_nonneg _ _), pieces, List.sum_cons,
    List.sum_map_mul_left _ (fun t : ℝ => t), h, h', sticks_ranked, ranked_norm (pieces_nonneg _ _)]
  simp

theorem pd_mass (u : unitInterval) (ω : Breaks) :
    ‖stick u (pd ω)‖ = (u:ℝ) + (1-u:ℝ)*‖pd ω‖ := by
  have h : Tendsto (fun d => stick u (sticks d ω)) atTop (𝓝 (stick u (pd ω))) :=
    stick_continuous.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (sticks_tendsto ω))
  apply tendsto_nhds_unique h.norm
  simp_rw [sticks_mass]
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul (sticks_tendsto ω).norm)

/-- No unallocated length survives with positive probability. -/
theorem pd_norm_ae : ∀ᵐ ω ∂uniforms, ‖pd ω‖ = 1 := by
  let F : Profile → ℝ := fun x => 1 - ‖x‖
  have hi : Integrable (fun ω => F (pd ω)) uniforms :=
    (integrable_const (1:ℝ)).mono' (by unfold F; fun_prop)
      (Eventually.of_forall fun ω => by
        change |1 - ‖pd ω‖| ≤ 1
        rw [abs_of_nonneg (sub_nonneg.mpr (pd_bound _))]
        exact sub_le_self _ (norm_nonneg _))
  have hm (u : unitInterval) : pdMean (F ∘ stick u) = (1-(u:ℝ))*pdMean F := by
    unfold pdMean
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Function.comp_apply, F, pd_mass]
    ring
  have hr := pdMean_rec (f := F) (C := 1) (by unfold F; fun_prop) (fun x hx => by
    rw [show F x = 1-‖x‖ from rfl, abs_of_nonneg (sub_nonneg.mpr hx)]
    exact sub_le_self _ (norm_nonneg _))
  rw [← uniform_interval] at hr
  have h : pdMean F = ((1:ℝ)/2) * pdMean F := by
    conv_lhs => rw [hr]
    simp_rw [hm]
    rw [integral_mul_const, uniform_interval (fun u => 1-u), intervalIntegral.integral_sub (g := fun u => u)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const,
      integral_id]
    norm_num
  have he : pdMean F = 0 := by linarith
  have hz := (integral_eq_zero_iff_of_nonneg (fun ω => sub_nonneg.mpr (pd_bound ω)) hi).mp he
  filter_upwards [hz] with ω hω
  exact (sub_eq_zero.mp hω).symm

theorem pdLaw_norm : ∀ᵐ z ∂(pdLaw : Measure Profile), ‖z‖ = 1 :=
  (ae_map_iff pd_measurable.aemeasurable
    (measurableSet_eq_fun (by fun_prop) (by fun_prop))).mpr pd_norm_ae

end
end AffineElliott
end
