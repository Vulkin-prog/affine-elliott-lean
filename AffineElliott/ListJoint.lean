module

public import AffineElliott.ListMarginal
public import AffineElliott.L1Joint

/-! # From rough observations to products of tests on intrinsically normalized lists -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH

def FullIntervals (I : ℝ → Finset ℕ) := ∀ᶠ X : ℝ in atTop, IntervalPoints X (2*X) (I X)

def closedDyad (X : ℝ) := Icc ⌈X⌉₊ ⌊2*X⌋₊

theorem closedDyad_full : FullIntervals closedDyad := by
  filter_upwards [eventually_ge_atTop (0:ℝ)] with X hx
  refine ⟨fun n hn => ?_, fun n hl hu => mem_Icc.mpr ⟨Nat.ceil_le.mpr hl.le, Nat.le_floor hu.le⟩⟩
  obtain ⟨h,h'⟩ := mem_Icc.mp hn
  exact ⟨Nat.ceil_le.mp h, (Nat.le_floor_iff (by positivity : 0 ≤ 2*X)).mp h'⟩

variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {w : ℕ → ℂ} {I : ℝ → Finset ℕ}

def roughProbe (A : Fin k → Probe SignedProfile) (X : ℝ) (j : Fin k) :=
  (profileObservation (A j) X).value (listCut X)

def fullProbe (A : Fin k → Probe SignedProfile) (j : Fin k) (n : ℕ) : ℂ :=
  (A j).test (signedList n)

theorem rough_probe_limit (hGRH : DirichletLNonvanishingRightOfHalf) (ha : Forms a b)
    (hM : 0 < M) (hw : Weight M w) (hi : FullIntervals I) (A : Fin k → Probe SignedProfile) :
    Tendsto (fun X : ℝ => joint a b (roughProbe A X) w (I X) / (X:ℂ)) atTop
      (𝓝 (cycle M w * (∏ j, (pdMean (fairTest (A j)):ℂ)))) := by
  have ht := tendsto_finsetProd (f := fun j X => (profileObservation (A j) X).mean X (listCut X))
    (a := fun j => (pdMean (fairTest (A j)):ℂ)) univ (fun j _ => observation_limit (A j))
  apply (ht.const_mul (cycle M w)).congr_dist
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨Y,hY⟩ := (separate_observations hGRH ha hM (α := 1/2) (by norm_num)
    (by norm_num) (half_pos hε)).exists
  filter_upwards [hi, eventually_ge_atTop Y, listCut_tendsto.eventually (eventually_ge_atTop Y),
    eventually_gt_atTop (1:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with X hI hX hcut hx hl
  have hp := zero_lt_one.trans hx
  have h := hY ⟨0,ha.1⟩ X hX (fun _ => listCut X) hcut
    (fun _ _ => by simp [listCut,sqrt_eq_rpow]) (fun _ => listCut_upper hx hl)
    (fun j => profileObservation (A j) X) w hw X (2*X) le_rfl (by linarith) le_rfl _ hI
  rw [show 2*X-X=X by ring,div_self (Complex.ofReal_ne_zero.mpr hp.ne'),one_mul] at h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
  exact h.trans_lt (half_lt_self hε)

theorem list_joint_error (ha : Forms a b) (hw : Weight M w)
    (A : Fin k → Probe SignedProfile) {J : Finset ℕ} {X : ℝ}
    (hi : InScale X J) (hx : (formSize a b:ℝ) ≤ X) (hX : 1 < X) (hl : 1 ≤ log X) :
    dist (joint a b (roughProbe A X) w J / (X:ℂ)) (joint a b (fullProbe A) w J / (X:ℂ)) ≤
    ((∑ j, (A j).K) * formSize a b * (6+log (formSize a b))) / √(log X) := by
  have hp := zero_lt_one.trans hX
  have hc : (1:ℝ) ≤ formSize a b := by exact_mod_cast formSize_pos a b
  rw [dist_comm, dist_eq_norm, ← sub_div, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
  apply (joint_change (F:=fullProbe A) (G:=roughProbe A X) ha hw (lin_in_scale ha hx hi)
    (fun j n _ => by simpa [fullProbe] using (A j).abs (signedList n))
    (fun j n hn => by
      rw [roughProbe, observation_test _ _ hn, Complex.norm_real, Real.norm_eq_abs]
      exact (A j).abs _)).trans
  calc
    _ ≤ ∑ j, (A j).K * ((formSize a b:ℝ)*X*(6+log (formSize a b)) / √(log X)) := by
      refine sum_le_sum fun j _ => le_trans ?_ (mul_le_mul_of_nonneg_left
        (list_truncation hX hc hl) (A j).nonneg)
      rw [mul_sum]
      exact sum_le_sum fun n hn => observation_error (A j) X (mem_Ioc.mp hn).1
    _ = _ := by rw [← sum_mul]; ring

theorem full_probe_limit (hGRH : DirichletLNonvanishingRightOfHalf) (ha : Forms a b)
    (hM : 0 < M) (hw : Weight M w) (hi : FullIntervals I) (A : Fin k → Probe SignedProfile) :
    Tendsto (fun X : ℝ => joint a b (fullProbe A) w (I X) / (X:ℂ)) atTop
      (𝓝 (cycle M w * (∏ j, (pdMean (fairTest (A j)):ℂ)))) := by
  apply (rough_probe_limit hGRH ha hM hw hi A).congr_dist
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_const_nhds.div_atTop (a:=(∑ j, (A j).K) * formSize a b * (6+log (formSize a b)))
      (tendsto_sqrt_atTop.comp tendsto_log_atTop))
  filter_upwards [hi, eventually_ge_atTop (formSize a b:ℝ), eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hI hx hX hl
  exact list_joint_error ha hw A (hI.inScale le_rfl le_rfl) hx hX hl

end
end AffineElliott
end
