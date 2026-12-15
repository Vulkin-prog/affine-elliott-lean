module

public import AffineElliott.RankedLists
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # Stick breaking and the ℓ¹ limit of ranked partial lists -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open TopologicalSpace MeasureTheory

instance profileSeparable : SeparableSpace Profile := by
  let t (s : Finset ℕ) (x : ℕ → ℝ) : Profile := ∑ i ∈ s, lp.single 1 i (x i)
  have hc (s : Finset ℕ) : Continuous (t s) :=
    continuous_finsetSum _ (fun i _ => (lp.isometry_single (p := 1) (E := fun _ : ℕ => ℝ) i
      ).continuous.comp (continuous_apply i))
  have hd : closure (⋃ s, Set.range (t s)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro f
    apply mem_closure_of_tendsto (lp.hasSum_single (by simp) f)
    exact Eventually.of_forall fun s => Set.mem_iUnion.mpr ⟨s, f.val, rfl⟩
  rw [← isSeparable_univ_iff, ← hd]
  exact (IsSeparable.iUnion (fun s => isSeparable_range (hc s))).closure

instance profileMeasurable : MeasurableSpace Profile := borel Profile

instance profileBorel : BorelSpace Profile := ⟨rfl⟩

/-- Insert the broken-off proportion and rescale all remaining lengths. -/
def stick (u : ℝ) (f : Profile) : Profile := insertMass u ((1-u) • f)

theorem insertMass_continuous : Continuous (fun p : ℝ × Profile => insertMass p.1 p.2) := by
  apply LipschitzWith.continuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  intro p q
  apply (insertMass_dist p.1 q.1 p.2 q.2).trans
  rw [← Real.dist_eq, Prod.dist_eq, NNReal.coe_ofNat, two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

theorem stick_continuous : Continuous (fun p : ℝ × Profile => stick p.1 p.2) :=
  insertMass_continuous.comp
    (show Continuous (fun p : ℝ × Profile => (p.1, (1-p.1) • p.2)) by fun_prop)

theorem stick_norm {u : ℝ} (hu : u ∈ unitInterval) {f : Profile} (hf : ‖f‖ ≤ 1) :
    ‖stick u f‖ ≤ 1 := by
  apply (insertMass_norm _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1, abs_of_nonneg (sub_nonneg.mpr hu.2)]
  nlinarith [hu.2]

theorem stick_contract {u : ℝ} (hu : u ≤ 1) (f g : Profile) :
    dist (stick u f) (stick u g) ≤ (1-u) * dist f g := by
  apply (insertMass_dist _ _ _ _).trans
  rw [sub_self, abs_zero, zero_add, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu), dist_eq_norm]

theorem stick_change (u v : ℝ) {f : Profile} (hf : ‖f‖ ≤ 1) :
    dist (stick u f) (stick v f) ≤ 2 * |u-v| := by
  apply (insertMass_dist _ _ _ _).trans
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
    show 1-u-(1-v) = v-u by ring, abs_sub_comm v u, two_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hf)

abbrev Breaks := ℕ → unitInterval

def dropBreak (ω : Breaks) : Breaks := fun i => ω (i+1)

def sticks : ℕ → Breaks → Profile
  | 0, _ => 0
  | d+1, ω => stick (ω 0) (sticks d (dropBreak ω))

theorem sticks_continuous (d : ℕ) : Continuous (sticks d) := by
  induction d with
  | zero => simp [show sticks 0 = (fun _ => 0) from funext (fun _ => rfl), continuous_const]
  | succ d ih =>
    have ht : Continuous dropBreak := continuous_pi fun _ => continuous_apply _
    exact stick_continuous.comp ((continuous_subtypeVal.comp (continuous_apply 0)).prodMk
      (ih.comp ht))

theorem sticks_bound (d : ℕ) (ω : Breaks) : ‖sticks d ω‖ ≤ 1 := by
  induction d generalizing ω with
  | zero => simp [sticks]
  | succ d ih => exact stick_norm (ω 0).property (ih _)

theorem sticks_mono (ω : Breaks) (i : ℕ) : Monotone (fun d => sticks d ω i) := by
  apply monotone_nat_of_le_succ
  intro d
  induction d generalizing i ω with
  | zero =>
    apply le_trans _ (insertMass_ge (ω 0) ((1-(ω 0:ℝ)) • sticks 0 (dropBreak ω)) i)
    simp [sticks]
  | succ d ih =>
    exact insertMass_mono le_rfl (fun n =>
      mul_le_mul_of_nonneg_left (ih (dropBreak ω) n) (sub_nonneg.mpr (ω 0).property.2)) i

theorem sticks_nonneg (ω : Breaks) (d i : ℕ) : 0 ≤ sticks d ω i :=
  sticks_mono ω i (Nat.zero_le d)

theorem sticks_cauchy (ω : Breaks) : CauchySeq (fun d => sticks d ω) := by
  have he {d e : ℕ} (h : d ≤ e) : dist (sticks e ω) (sticks d ω) =
      ‖sticks e ω‖ - ‖sticks d ω‖ :=
    profile_mono_dist (sticks_nonneg ω d) (fun i => sticks_mono ω i h)
  have hm : Monotone (fun d => ‖sticks d ω‖) :=
    fun _ _ h => sub_nonneg.mp ((he h) ▸ dist_nonneg)
  have hc := (tendsto_atTop_ciSup hm ⟨1, by rintro _ ⟨d,rfl⟩; exact sticks_bound d ω⟩).cauchySeq
  rw [Metric.cauchySeq_iff'] at hc ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := hc ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [he hn]
  simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hm hn))] using hN n hn

/-- Ranked stick-breaking lengths. The limit exists for every sequence of breaks. -/
def pd (ω : Breaks) : Profile := (cauchySeq_tendsto_of_complete (sticks_cauchy ω)).choose

theorem sticks_tendsto (ω : Breaks) : Tendsto (fun d => sticks d ω) atTop (𝓝 (pd ω)) :=
  (cauchySeq_tendsto_of_complete (sticks_cauchy ω)).choose_spec

theorem pd_bound (ω : Breaks) : ‖pd ω‖ ≤ 1 :=
  le_of_tendsto (sticks_tendsto ω).norm (Eventually.of_forall fun d => sticks_bound d ω)

@[fun_prop] theorem pd_measurable : Measurable pd :=
  measurable_of_tendsto_metrizable (fun d => (sticks_continuous d).measurable)
    (tendsto_pi_nhds.mpr sticks_tendsto)

theorem pd_unfold (ω : Breaks) : pd ω = stick (ω 0) (pd (dropBreak ω)) := by
  apply tendsto_nhds_unique ((sticks_tendsto ω).comp (tendsto_add_atTop_nat 1))
  exact stick_continuous.continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (sticks_tendsto (dropBreak ω)))

end
end AffineElliott
end
