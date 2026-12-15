module

public import AffineElliott.PolynomialSplit
public import AffineElliott.BlockCycle

/-! # Uniformly bounded tests for a large polynomial correlation on a mesh -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Polynomial

variable {d q m u : ℕ} {U f : ℕ → ℂ} {F : ℝ → ℂ} {K L δ : ℝ}

def RealTest.pull (p : RealTest d) (a b : ℝ) : RealTest d :=
  ⟨_,comp_affine_degree p.degree a b⟩

theorem RealTest.pull_eval (p : RealTest d) (a b x : ℝ) :
    (p.pull a b).poly.eval x = p.poly.eval (a+b*x) := by
  rw [pull,eval_comp,affinePoly_eval]

def meshWeight (q : ℕ) (U : ℕ → ℂ) (u m : ℕ) (F : ℝ → ℂ) (n : ℕ) :=
  U (u+(q*m-m)+n) * unitPad F (((n:ℝ)-m)/m)

theorem mesh_at (hq : 0 < q) (hU : Weight q U) (u : ℕ) (F : ℝ → ℂ) {j : ℕ} (hj : j < m) :
    meshWeight q U u m F (m+j) = U (u+j) * F (j/(m:ℝ)) := by
  have h := Nat.le_mul_of_pos_left m hq
  have hm : 0 < m := by omega
  rw [meshWeight,show u+(q*m-m)+(m+j) = u+j+q*m by omega,
    periodic_enlarge hU.1 (dvd_mul_right q m),Nat.cast_add,add_sub_cancel_left,
    unitPad,Set.indicator_of_mem]
  exact ⟨by positivity,(div_lt_one (by positivity : (0:ℝ) < m)).mpr (by exact_mod_cast hj)⟩

theorem mesh_weight (hU : Weight q U) (u : ℕ) (hm : 0 < m)
    (hf : UnitAmplitude F) (hl : UnitLipschitz L F) :
    WeylWeight (Ico m (m+m)) m q L (meshWeight q U u m F) := by
  refine ⟨fun n => U (u+(q*m-m)+n),fun n => unitPad F (((n:ℝ)-m)/m),
    ⟨fun n => by dsimp; rw [← add_assoc,hU.1 _],fun _ => hU.2 _⟩,⟨fun _ => hf.pad _,?_⟩,rfl⟩
  have h (n : ℕ) (hn : n ∈ Ico m (m+m)) :
      ((n:ℝ)-m)/m ∈ Set.Ico (0:ℝ) 1 := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
    refine ⟨div_nonneg (sub_nonneg.mpr (by exact_mod_cast h₁)) (by positivity),
      (div_lt_one (by positivity : (0:ℝ) < m)).mpr ?_⟩
    rw [sub_lt_iff_lt_add]
    exact_mod_cast h₂
  intro n hn r hr he
  dsimp only
  rw [unitPad,Set.indicator_of_mem (h r hr),Set.indicator_of_mem (h n hn)]
  refine (hl _ (Set.Ico_subset_Icc_self (h r hr)) _ (Set.Ico_subset_Icc_self (h n hn))).trans_eq ?_
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,Nat.abs_cast,
    abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr he))]
  ring

def OnGrid (f U : ℕ → ℂ) (u m : ℕ) (F : ℝ → ℂ) :=
  ∀ j < m, f (u+j) = U (u+j) * F (j/(m:ℝ))

theorem mesh_compare (hq : 0 < q) (hU : Weight q U) (h : OnGrid f U u m F) (p : RealTest d) :
    blockAvg (polyTwist f p.poly) u m =
      blockAvg (polyTwist (meshWeight q U u m F) (p.pull ((u:ℝ)-m) 1).poly) m m := by
  rw [blockAvg_range,blockAvg_range,cycle,cycle]
  refine congrArg (fun z : ℂ => z/m) (sum_congr rfl fun j hj => ?_)
  rw [polyTwist,polyTwist,h j (mem_range.mp hj),mesh_at hq hU _ _ (mem_range.mp hj),
    RealTest.pull_eval,Nat.cast_add,Nat.cast_add,one_mul,← add_assoc,sub_add_cancel]

theorem mesh_factor (hq : 0 < q) (hU : Weight q U) (u : ℕ) (hm : 0 < m)
    (F : ℝ → ℂ) (p : RealTest d) (R : RationalTest d) :
    blockAvg (polyTwist (meshWeight q U u m F) p.poly) m m =
      gridAvg ((R.move m u).row U) u m (unitTwist F (TestError p R m).poly) := by
  rw [blockAvg_range,gridAvg,cycle,cycle]
  refine congrArg (fun z : ℂ => z/m) (sum_congr rfl fun j hj => ?_)
  rw [polyTwist,mesh_at hq hU _ _ (mem_range.mp hj),split_phase p R hm,
    RationalTest.row,polyTwist,unitTwist]
  ring

theorem pair_eval (h : OnGrid f U u m F) (R : RationalTest d) (p : RealTest d) :
    ∃ r : RealTest d, blockAvg (polyTwist f r.poly) u m =
      gridAvg (R.row U) u m (unitTwist F p.poly) := by
  let t := p.pull (-(u:ℝ)/m) (m:ℝ)⁻¹
  refine ⟨⟨_,natDegree_add_le_of_degree_le R.real.degree t.degree⟩,?_⟩
  rw [blockAvg_range,gridAvg,cycle,cycle]
  refine congrArg (fun z : ℂ => z/m) (sum_congr rfl fun j hj => ?_)
  have he : t.poly.eval (↑(u+j):ℝ) = p.poly.eval (j/(m:ℝ)) := by
    rw [show t = p.pull _ _ from rfl,RealTest.pull_eval,Nat.cast_add]
    congr 1
    ring
  rw [polyTwist,h _ (mem_range.mp hj),eval_add,turn_add,he,RationalTest.row,polyTwist,unitTwist]
  ring

/-- A common period and Lipschitz bound are sufficient for every score
above the threshold. The identity of scores is exact. -/
theorem mesh_detection (d : ℕ) (hq : 0 < q) (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ Q : ℕ, 0 < Q ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m : ℕ in atTop,
      ∀ U : ℕ → ℂ, Weight q U → ∀ F : ℝ → ℂ, UnitAmplitude F → UnitLipschitz L F →
      ∀ (f : ℕ → ℂ) (u : ℕ), OnGrid f U u m F →
      ∀ p : RealTest d, δ ≤ ‖blockAvg (polyTwist f p.poly) u m‖ →
        ∃ (R : RationalTest d) (v : RealTest d), R.q = Q ∧
        UnitLipschitz K (unitTwist F v.poly) ∧ blockAvg (polyTwist f p.poly) u m =
          gridAvg (R.row U) u m (unitTwist F v.poly) := by
  obtain ⟨Q,hQ,B,hB,hw⟩ := weighted_weyl d q hq L hL δ hδ
  refine ⟨Q,hQ,L+splitCost d B,add_nonneg hL (splitCost_nonneg d hB),?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hw,eventually_gt_atTop 0]
    with m hw' hm U hu F hf hl f u h p hp
  let r := p.pull ((u:ℝ)-m) 1
  have hb : RationalBox d Q m B r.poly := by
    apply hw' _ (natural_scale m) _ (mesh_weight hu u hm hf hl) _ r.degree
    rw [mesh_compare hq hu h p,blockAvg,norm_div,Complex.norm_natCast] at hp
    exact (le_div_iff₀ (by positivity : (0:ℝ) < m)).mp hp
  let R := roundedTest r Q hQ
  refine ⟨R.move m u,TestError r R m,rfl,hl.twist hf (rounded_lipschitz hQ hm hB hb),?_⟩
  exact (mesh_compare hq hu h p).trans (mesh_factor hq hu u hm F r R)

theorem onGrid_exists (U : ℕ → ℂ) (u m : ℕ) (F : ℝ → ℂ) :
    ∃ f : ℕ → ℂ, OnGrid f U u m F := by
  refine ⟨fun n => U n * F ((↑(n-u):ℝ)/m), fun j _ => ?_⟩
  simp

theorem UnitLipschitz.cont {F : ℝ → ℂ} (h : UnitLipschitz K F) :
    ContinuousOn F (Set.Icc 0 1) := by
  apply LipschitzOnWith.continuousOn (K:=⟨|K|,abs_nonneg _⟩)
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm,Real.dist_eq]
  exact (h x hx y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _))

theorem mesh_pair_le (h : OnGrid f U u m F) (hm : 0 < m) (R : RationalTest d)
    (v : RealTest d) : ‖gridAvg (R.row U) u m (unitTwist F v.poly)‖ ≤ blockMax d f u m := by
  obtain ⟨p,hp⟩ := pair_eval h R v
  rw [← hp]
  exact le_blockMax hm p f u

theorem mesh_pair_limit (hq : 0 < q) (hu : Weight q U) (hf : UnitAmplitude F)
    (hl : UnitLipschitz L F) (u : ℕ) (R : RationalTest d) (v : RealTest d) :
    Tendsto (fun n => ‖gridAvg (R.row U) u n (unitTwist F v.poly)‖)
      atTop (𝓝 (‖R.avg q U‖ * ‖unitIntegral (unitTwist F v.poly)‖)) := by
  rw [← norm_mul]
  exact (grid_fixed (Nat.mul_pos hq R.pos) (R.weight hu) (F:=unitTwist F v.poly)
    (hf.twist _) (unitTwist_cont hl.cont _) (fun _ => u)).norm

end
end AffineElliott
end
