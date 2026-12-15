module

public import AffineElliott.QuietSum

/-! # Joint sign and rough-part tests in one parallel class -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
variable {k : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ}
  {α : ℝ} {X : ℕ → ℝ} {y : ℕ → Fin (k+1) → ℝ} {e : Fin (k+1) → Bool}

def Cutoffs (X : ℕ → ℝ) (y : ℕ → Fin (k+1) → ℝ) (α : ℝ) :=
  Tendsto (fun i => y i 0) atTop atTop ∧ (∀ᶠ i in atTop, y i 0 ≤ X i) ∧
  ∀ᶠ i in atTop, ∀ j : Fin k, exp ((log (X i))^α) ≤ y i j.succ ∧ y i j.succ ≤ X i

def component (A : Fin (k+1) → Observation) (y : Fin (k+1) → ℝ)
    (e : Fin (k+1) → Bool) := fun j => ((A j).site (y j) (e j)).general

def obs (a : Fin (k+1) → ℕ) (b : Fin (k+1) → ℤ) (A : Fin (k+1) → Observation)
    (y : Fin (k+1) → ℝ) (n : ℕ) :=
  ∏ j, (A j).value (y j) (lin (a j) (b j) n)

def expected (A : Fin (k+1) → Observation) (x : ℝ) (y : Fin (k+1) → ℝ) :=
  ∏ j, (A j).mean x (y j)

theorem unit_fit {s : Fin (k+1) → GeneralSite} (v : Fin (k+1) → ℝ) {x : ℝ}
    (hx : 0 ≤ x) (h : ∀ j, (s j).f = parityPhase false) :
    SystemFit v s (fun _ => trivialFit) x 1 := by
  constructor
  · intro l
    simp only [trivialFit,moment,mul_zero,sum_const_zero,abs_zero,one_mul]
    positivity
  intro j
  refine ⟨by simp [trivialFit],?_⟩
  rw [h,zero_charge]
  exact zero_le_one

theorem quiet_component (hG : FreeAssumption k) (ha : Forms a b) (hα : 0 < α)
    (hu : α ≤ 1) (hX : Tendsto X atTop atTop) (hy : Cutoffs X y α)
    (A : ℕ → Fin (k+1) → Observation) (e : Fin (k+1) → Bool) :
    Quiet X (fun i n => raw a b (component (A i) (y i) e) n -
      ∏ j, ((A i j).site (y i j) (e j)).parityMean (e j) (X i)) := by
  let s := fun i => component (A i) (y i) e
  have hs : FreeSites X s α := by
    intro R
    filter_upwards [hy.1.eventually_ge_atTop R,hy.2.1,hy.2.2] with i hi hi' ht
    exact ⟨hi,hi',ht⟩
  have he : ∀ i j, (s i j).f = parityPhase (e j) := fun _ _ => rfl
  by_cases ht : ∃ j, e j = true
  · obtain ⟨j,hj⟩ := ht
    have hz (i) : (∏ l, ((A i l).site (y i l) (e l)).parityMean (e l) (X i)) = 0 :=
      prod_eq_zero (mem_univ j) (by simp [PhaseSite.parityMean,hj])
    simp only [hz,sub_zero]
    exact quiet_of_noFit hG ha hα hu hX hs (parity_noFit hG ha hα hu hX hs he ⟨j,hj⟩)
  push Not at ht
  have ht (j) : e j = false := by simpa using ht j
  have hf (i j) : (s i j).f = parityPhase false := by rw [he,ht j]
  have hr := quiet_difference hG ha hα hu (K:=1) (e:=fun _ _ => trivialFit) le_rfl hX hs
    ((hX.eventually_ge_atTop 0).mono fun i hi => unit_fit _ hi (hf i))
  apply hr.congr hX
  have hl := eventually_all.mpr fun j => lin_large (ha.2.1 j) (b j)
  filter_upwards [hl] with n hn i
  apply congrArg (raw a b (s i) n - ·)
  unfold model freeModel siteRow
  rw [one_mul]
  refine prod_congr rfl fun j _ => ?_
  let t := (A i j).site (y i j) (e j)
  change t.approx (X i) _ trivialFit.H _ = t.parityMean (e j) _
  rw [trivial_predict (show t.f = parityPhase false from hf i j),PhaseSite.predict,positivePart,
    ite_eq_right (hn j).ne',ht j]

theorem quiet_observation (hG : FreeAssumption k) (ha : Forms a b) (hα : 0 < α)
    (hu : α ≤ 1) (hX : Tendsto X atTop atTop) (hy : Cutoffs X y α)
    (A : ℕ → Fin (k+1) → Observation) :
    Quiet X (fun i n => obs a b (A i) (y i) n - expected (A i) (X i) (y i)) := by
  apply (Quiet.sum (quiet_component hG ha hα hu hX hy A)).congr hX
  refine Eventually.of_forall fun n i => ?_
  rw [sum_sub_distrib,expected,expand_means]
  simp only [obs,Observation.expand,Fintype.prod_sum,raw,markedRow,siteRow,one_mul]
  rfl

end Directions

end
end AffineElliott
end
