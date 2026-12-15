module

public import AffineElliott.ZeroGrid
public import AffineElliott.RefinedBlocks

/-! # Control and invariance of the continuous polynomial supremum -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory Polynomial

variable {k d u m : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {F : ℝ → ℂ}

def unitMax (d : ℕ) (F : ℝ → ℂ) :=
  ⨆ p : RealTest d, ‖unitIntegral (unitTwist F p.poly)‖

theorem unitMax_nonneg (d : ℕ) (F : ℝ → ℂ) : 0 ≤ unitMax d F :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem unitIntegral_le (hf : UnitAmplitude F) : ‖unitIntegral F‖ ≤ 1 :=
  (norm_setIntegral_le_of_norm_le_const measure_Ico_lt_top
    (fun x hx => hf.2 x (Set.Ico_subset_Icc_self hx))).trans_eq (by simp)

theorem unitTwist_cont (hf : ContinuousOn F (Set.Icc 0 1)) (p : Polynomial ℝ) :
    ContinuousOn (unitTwist F p) (Set.Icc 0 1) :=
  hf.mul (turn_continuous.comp p.continuous).continuousOn

theorem unitMax_le (hf : UnitAmplitude F) (d : ℕ) : unitMax d F ≤ 1 :=
  ciSup_le fun p => unitIntegral_le (hf.twist p.poly)

theorem le_unitMax (hf : UnitAmplitude F) (p : RealTest d) :
    ‖unitIntegral (unitTwist F p.poly)‖ ≤ unitMax d F :=
  le_ciSup (show BddAbove (Set.range fun t : RealTest d => ‖unitIntegral (unitTwist F t.poly)‖) from
    ⟨1,by rintro _ ⟨t,rfl⟩; exact unitIntegral_le (hf.twist t.poly)⟩) p

theorem double_unitTwist (F : ℝ → ℂ) (p r : Polynomial ℝ) :
    unitTwist (unitTwist F p) r = unitTwist F (p+r) := by
  ext x
  simp [unitTwist,turn_add,mul_assoc]

theorem unitMax_twist (hf : UnitAmplitude F) (p : RealTest d) :
    unitMax d (unitTwist F p.poly) = unitMax d F := by
  apply le_antisymm
  · apply ciSup_le
    intro r
    rw [double_unitTwist]
    exact le_unitMax hf ⟨_,natDegree_add_le_of_degree_le p.degree r.degree⟩
  apply ciSup_le
  intro r
  have h := le_unitMax (F:=unitTwist F p.poly) (hf.twist p.poly)
    (⟨r.poly-p.poly,(natDegree_sub_le _ _).trans (max_le r.degree p.degree)⟩ : RealTest d)
  simpa only [double_unitTwist,add_sub_cancel] using h

theorem blockMax_twist {f : ℕ → ℂ} (hm : 0 < m) (u : ℕ) (p : RealTest d) :
    blockMax d (polyTwist f p.poly) u m = blockMax d f u m := by
  have eq (r : Polynomial ℝ) : polyTwist (polyTwist f p.poly) r =
      polyTwist f (p.poly+r) := by
    ext x
    simp [polyTwist,turn_add,mul_assoc]
  apply le_antisymm
  · apply ciSup_le
    intro r
    rw [eq]
    exact le_blockMax hm ⟨_,natDegree_add_le_of_degree_le p.degree r.degree⟩ f u
  apply ciSup_le
  intro r
  have h := le_blockMax hm
    (⟨r.poly-p.poly,(natDegree_sub_le _ _).trans (max_le r.degree p.degree)⟩ : RealTest d)
      (polyTwist f p.poly) u
  simpa only [eq,add_sub_cancel] using h

def unitSample (F : ℝ → ℂ) (m j : ℕ) := F (j/(m:ℝ))

theorem unitSample_limit (hf : UnitAmplitude F) (hc : ContinuousOn F (Set.Icc 0 1)) :
    Tendsto (fun m => cycle m (unitSample F m)) atTop (𝓝 (unitIntegral F)) := by
  simpa [gridAvg,cycle,unitSample] using grid_fixed one_pos (weight_one 1) hf hc (fun _ => 0)

theorem unitSample_control (p : RealTest d) (F : ℝ → ℂ) (hm : 0 < m) :
    ‖cycle m (unitSample (unitTwist F p.poly) m)‖ ≤
      3*blockGowers (d+1) (unitSample F m) 0 m := by
  let r : RealTest d := ⟨_,comp_affine_degree p.degree 0 (m:ℝ)⁻¹⟩
  have he : unitSample (unitTwist F p.poly) m = polyTwist (unitSample F m) r.poly := by
    funext j
    simp only [unitSample,unitTwist,polyTwist,r,eval_comp,affinePoly_eval,zero_add,
      div_eq_inv_mul]
  rw [he]
  simpa only [blockAvg_range,zero_add] using block_eval_control hm r (unitSample F m) 0

theorem unitMax_control (hf : UnitAmplitude F) (hc : ContinuousOn F (Set.Icc 0 1)) (d : ℕ) :
    unitMax d F ≤ 3 * realCubeMoment (d+1) F ^ (((2^(d+1):ℕ):ℝ)⁻¹) := by
  have hh := real_grid_constant (V:=unitSample F) (a:=fun _ => 0) tendsto_id hf hc
    (Eventually.of_forall fun _ _ _ => by rw [zero_add]; rfl) d
  have h := hh.rpow_const (Or.inr (by positivity : 0 ≤ (((2^(d+1):ℕ):ℝ)⁻¹)))
  simp only [pow_rpow_inv_natCast (blockGowers_nonneg _ _ _ _) (by positivity :
    (2:ℕ)^(d+1) ≠ 0),id_eq] at h
  apply ciSup_le
  intro p
  exact le_of_tendsto_of_tendsto
    (unitSample_limit (hf.twist p.poly) (unitTwist_cont hc p.poly)).norm (h.const_mul 3)
    ((eventually_gt_atTop 0).mono fun _ hm => unitSample_control p F hm)

/-- The normalized real interval maximum after changing variables to
x in [0,1]. The test coefficients are unrestricted at each scale. -/
def logMax (d : ℕ) (a : Fin k → ℕ) (b : Fin k → ℤ) (t : Fin k → ℝ) (u m : ℕ) :=
  unitMax d (logUnit a b t u m)

theorem logMax_control (ha : Forms a b) (hu : 2*shiftRadius (beta a b) ≤ u)
    (t : Fin k → ℝ) (m d : ℕ) :
    |logMax d a b t u m| ≤ 1 ∧ |logMax d a b t u m| ≤ 3 * logRoot d a b t u m := by
  have h := logUnit_bound a b t u m
  rw [logMax,abs_of_nonneg (unitMax_nonneg _ _)]
  exact ⟨unitMax_le h d,unitMax_control h (logUnit_cont ha hu t m) d⟩

end
end AffineElliott
end
