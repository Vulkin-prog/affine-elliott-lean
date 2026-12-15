module

public import AffineElliott.ResidualPhase
public import AffineElliott.SampleLimits

/-! # Local logarithmic phases after a polynomial twist -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k d : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {t : Fin k → ℝ} {X K : ℝ} {u m : ℕ}

def logUnit (a : Fin k → ℕ) (b : Fin k → ℤ) (t : Fin k → ℝ) (u m : ℕ) :=
  unitPhase (logPhase a b t) u m

def logMoment (d : ℕ) (a : Fin k → ℕ) (b : Fin k → ℤ) (t : Fin k → ℝ) (u m : ℕ) :=
  realCubeMoment (d+1) (logUnit a b t u m)

theorem logUnit_bound (a : Fin k → ℕ) (b : Fin k → ℤ) (t : Fin k → ℝ) (u m : ℕ) :
    UnitAmplitude (logUnit a b t u m) := unitPhase_bound (logPhase_measurable _ _ _) _ _

theorem logUnit_cont (ha : Forms a b) (hu : 2*shiftRadius (beta a b) ≤ u)
    (t : Fin k → ℝ) (m : ℕ) : ContinuousOn (logUnit a b t u m) (Set.Icc 0 1) :=
  unitPhase_cont (Nat.cast_nonneg m) fun _ h =>
    (logPhase_deriv ha t (translate_pos hu h.1)).continuousAt.continuousWithinAt

theorem logMoment_bounds (ha : Forms a b) (hu : 2*shiftRadius (beta a b) ≤ u)
    (t : Fin k → ℝ) (d m : ℕ) :
    0 ≤ logMoment d a b t u m ∧ logMoment d a b t u m ≤ 1 :=
  realCube_bounds (logUnit_bound _ _ _ _ _) (logUnit_cont ha hu t m) d

def unitTwist (F : ℝ → ℂ) (p : Polynomial ℝ) (x : ℝ) := F x * turn (p.eval x)

def rescalePoly (u m : ℕ) (p : Polynomial ℝ) := p.comp (affinePoly u m)

theorem rescalePoly_degree {p : Polynomial ℝ} (hp : p.natDegree ≤ d) (u m : ℕ) :
    (rescalePoly u m p).natDegree ≤ d := comp_affine_degree hp _ _

theorem rescalePoly_eval (p : Polynomial ℝ) (u m : ℕ) (x : ℝ) :
    (rescalePoly u m p).eval x = p.eval (u+m*x) := by
  rw [rescalePoly,Polynomial.eval_comp,affinePoly_eval]

def UnitLipschitz (L : ℝ) (F : ℝ → ℂ) :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, ‖F x-F y‖ ≤ L * |x-y|

theorem log_remainder (ha : Forms a b) (hX : 2*shiftRadius (beta a b) ≤ X) (hu : X ≤ u)
    (hb : localFrequency (beta a b) t X m (d+1) ≤ K) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ UnitLipschitz (slopeCost (beta a b) d * K)
      (unitTwist (logUnit a b t u m) (rescalePoly u m p)) := by
  let v := beta a b
  have hp : 0 < X := by linarith [shiftRadius_ge (beta a b)]
  let L := slopeCost v d * momentSize v t X / X^(d+1)
  have hl : 0 ≤ L := div_nonneg (mul_nonneg (slopeCost_nonneg _ _)
    (momentSize_nonneg _ _ hp.le)) (by positivity)
  have ht (x : ℝ) (hx : x ∈ Set.Icc (u:ℝ) (u+m:ℝ)) := translate_pos hX (hu.trans hx.1)
  obtain ⟨r,hr,_,hr'⟩ := polynomial_remainder (a:=(u:ℝ)) (Nat.cast_nonneg m) hl d
    (logPhase a b t) (logSlope v t) (fun x h => logPhase_deriv ha t (ht x h))
    (fun _ x h => logSlope_deriv _ _ (ht x h))
    (fun _ h => slope_upper ha.2.2 hX (hu.trans h.1) t d)
  refine ⟨-turnScale r,(Polynomial.natDegree_neg _).trans_le ((turnScale_degree r).trans hr),?_⟩
  intro x hx y hy
  simp only [unitTwist,rescalePoly_eval,logUnit,unitPhase,remove_polynomial]
  apply (wave_diff _ _ _).trans
  have hi (r : ℝ) (h : r ∈ Set.Icc (0:ℝ) 1) : (u:ℝ)+m*r ∈ Set.Icc (u:ℝ) (u+m:ℝ) :=
    ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h.1),
      add_le_add_right (mul_le_of_le_one_right (Nat.cast_nonneg _) h.2) _⟩
  apply (hr' _ (hi x hx) _ (hi y hy)).trans
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (slopeCost_nonneg _ _))
  unfold L localFrequency v
  rw [div_pow,pow_succ (m:ℝ)]
  exact le_of_eq (by ring)

theorem log_grid (φ : ℝ → ℝ) (U : ℕ → ℂ) (u m : ℕ) (p : Polynomial ℝ)
    (j : ℕ) (hj : j < m) :
    polyTwist (phaseRow U φ) p (u+j) =
    U (u+j) * unitTwist (unitPhase φ u m) (rescalePoly u m p) (j/(m:ℝ)) := by
  have h : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : m ≠ 0)).ne'
  rw [polyTwist,phaseRow,unitTwist,unitPhase,rescalePoly_eval,mul_div_cancel₀ _ h,
    Nat.cast_add,mul_assoc]

theorem eventual_choice {ι E : Type*} [Nonempty E] {l : Filter ι} {P : ι → E → Prop}
    (h : ∀ᶠ i in l, ∃ x, P i x) : ∃ f : ι → E, ∀ᶠ i in l, P i (f i) := by
  choose! f hf using (show ∀ i, (∃ x, P i x) → ∃ x, P i x from fun _ h => h)
  exact ⟨f,h.mono fun i hi => hf i hi⟩

variable {q : ℕ} {X : ℕ → ℝ} {t : ℕ → Fin k → ℝ}
    {u m : ℕ → ℕ} {U : ℕ → ℕ → ℂ}

theorem log_adjustment (ha : Forms a b) (hX : Tendsto X atTop atTop)
    (hu : ∀ᶠ i in atTop, X i ≤ u i)
    (hb : ∀ᶠ i in atTop, localFrequency (beta a b) (t i) (X i) (m i) (d+1) ≤ K) :
    ∃ p : ℕ → Polynomial ℝ, ∀ᶠ i in atTop, (p i).natDegree ≤ d ∧
      UnitLipschitz (slopeCost (beta a b) d * K) (unitTwist
        (logUnit a b (t i) (u i) (m i)) (rescalePoly (u i) (m i) (p i))) := by
  apply eventual_choice (P:=fun i (p : Polynomial ℝ) => p.natDegree ≤ d ∧
    UnitLipschitz (slopeCost (beta a b) d * K)
      (unitTwist (logUnit a b (t i) (u i) (m i)) (rescalePoly (u i) (m i) p)))
  filter_upwards [hX.eventually_ge_atTop (2*shiftRadius (beta a b)),hu,hb] with i hx hu' hb'
  exact log_remainder ha hx hu' hb'

theorem log_low_factor (ha : Forms a b) (hq : 0 < q) (hU : ∀ᶠ i in atTop, Weight q (U i))
    (hX : Tendsto X atTop atTop) (hm : Tendsto m atTop atTop)
    (hu : ∀ᶠ i in atTop, X i ≤ u i)
    (hb : ∀ᶠ i in atTop, localFrequency (beta a b) (t i) (X i) (m i) (d+1) ≤ K) :
    Tendsto (fun i =>
      blockGowers (d+1) (phaseRow (U i) (logPhase a b (t i))) (u i) (m i) ^ (2^(d+1)) -
      residueMoment (d+1) q (U i) * logMoment d a b (t i) (u i) (m i)) atTop (𝓝 0) := by
  obtain ⟨p,hp⟩ := log_adjustment ha hX hu hb
  let V := fun i => polyTwist (phaseRow (U i) (logPhase a b (t i))) (p i)
  let F := fun i => unitTwist (logUnit a b (t i) (u i) (m i)) (rescalePoly (u i) (m i) (p i))
  have hf : RegularUnit F := regular_lip
    (Eventually.of_forall fun i => (logUnit_bound _ _ _ _ _).twist _)
    (K:=slopeCost (beta a b) d * K) (hp.mono fun _ h => h.2)
  apply (cube_factor (a:=u) (V:=V) hq hU hm hf
    (Eventually.of_forall fun i => log_grid _ _ _ _ _) d).congr'
  filter_upwards [hp,hu,hX.eventually_ge_atTop (2*shiftRadius (beta a b))] with i hi hh hx
  unfold V F unitTwist logMoment
  rw [blockGowers_poly hi.1,realCube_poly (logUnit_bound _ _ _ _ _)
    (logUnit_cont ha (hx.trans hh) _ _) (rescalePoly_degree hi.1 _ _)]

theorem residue_scale {q : ℕ} (hq : 0 < q) (c : ℂ) (w : ℕ → ℂ) (d : ℕ) :
    residueMoment (d+1) q (fun n => c * w n) = ‖c‖^(2^(d+1)) * residueMoment (d+1) q w := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [residueMoment_eq,residueMoment_eq,← OAI.Erdos3.gowersNorm_pow,
    ← OAI.Erdos3.gowersNorm_pow,OAI.Erdos3.gowersNorm_const_mul,mul_pow]

end
end AffineElliott
end
