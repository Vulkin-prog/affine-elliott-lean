module

public import AffineElliott.Threshold

/-! # Time, residues and any chosen set of rational coordinates -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LimitLaw
open MeasureTheory

/-- A finite time slice. The residue numbered m has modulus m+1.
We take the state space on the slice itself. -/
structure Slice (Ω : Type*) [MeasurableSpace Ω] where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  ordered : lo ≤ hi
  time : Ω → ℝ
  res : ℕ → Ω → ℕ
  letter : ℚ → Ω → ℂ
  range : ∀ y, lo < time y ∧ time y ≤ hi
  disk : ∀ j y, ‖letter j y‖ ≤ 1
  clock : Measurable time
  residue : ∀ m, Measurable (res m)
  coord : ∀ j, Measurable (letter j)

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {T : Slice Ω} {A B : Set ℚ} {U V : Set Ω} {q : ℚ} {k : ℕ}
  {j : Fin k → ℚ} {c : Fin k → Bool} {f : Ω → ℂ}

abbrev Tests := Finset (ℕ × ℕ)

def base (T : Slice Ω) (a : ℝ) (D : Tests) : Set Ω :=
  {y | T.time y ≤ a ∧ ∀ d ∈ D, T.res d.1 y = d.2}

def part (b : Bool) (z : ℂ) := if b then z.im else z.re

def cut (T : Slice Ω) (q : ℚ) (b : Bool) (a : ℝ) :=
  {y | part b (T.letter q y) < a}

theorem measurable_part (T : Slice Ω) (q : ℚ) (b : Bool) :
    Measurable (fun y => part b (T.letter q y)) := by
  cases b
  · exact (T.coord q).re
  · exact (T.coord q).im

theorem part_bound (T : Slice Ω) (q : ℚ) (b : Bool) (y : Ω) :
    |part b (T.letter q y)| ≤ 1 := by
  cases b
  · exact (Complex.abs_re_le_norm _).trans (T.disk q y)
  · exact (Complex.abs_im_le_norm _).trans (T.disk q y)

theorem measurable_base (T : Slice Ω) (a : ℝ) (D : Tests) : MeasurableSet (base T a D) := by
  have he : base T a D = {y | T.time y ≤ a} ∩ ⋂ d ∈ D, {y | T.res d.1 y = d.2} := by
    ext; simp [base]
  rw [he]
  exact (measurableSet_le T.clock measurable_const).inter (MeasurableSet.biInter D.finite_toSet.countable
    fun d _ => measurableSet_eq_fun (T.residue d.1) measurable_const)

theorem measurable_cut (T : Slice Ω) (q : ℚ) (b : Bool) (a : ℝ) :
    MeasurableSet (cut T q b a) :=
  measurableSet_lt (measurable_part ..) measurable_const

theorem base_univ (T : Slice Ω) : base T T.hi ∅ = Set.univ := by
  ext y
  simp [base,(T.range y).2]

theorem base_inter (T : Slice Ω) (a b : ℝ) (D E : Tests) :
    base T a D ∩ base T b E = base T (min a b) (D ∪ E) := by
  ext y
  simp only [base,Set.mem_inter_iff,Set.mem_ofPred_eq,le_min_iff,mem_union]
  grind

inductive Cell (T : Slice Ω) (A : Set ℚ) : Set Ω → Prop
  | start (a : ℝ) (D : Tests) : Cell T A (base T a D)
  | step {U : Set Ω} (h : Cell T A U) {q : ℚ} (hq : q ∈ A) (b : Bool) (a : ℝ) :
      Cell T A (cut T q b a ∩ U)

theorem Cell.full (T : Slice Ω) (A : Set ℚ) : Cell T A Set.univ :=
  base_univ T ▸ Cell.start (A:=A) T.hi ∅

theorem Cell.inter (hu : Cell T A U) (hv : Cell T A V) : Cell T A (U ∩ V) := by
  induction hu with
  | start a D =>
    induction hv with
    | start b E => rw [base_inter]; exact .start ..
    | step _ h b c ih =>
      rw [Set.inter_left_comm]
      exact .step ih h b c
  | step _ h b c ih =>
    rw [Set.inter_assoc]
    exact .step ih h b c

theorem Cell.measurable (hu : Cell T A U) : MeasurableSet U := by
  induction hu with
  | start => exact measurable_base ..
  | step _ _ _ _ ih => exact (measurable_cut ..).inter ih

@[instance_reducible] def field (T : Slice Ω) (A : Set ℚ) := MeasurableSpace.generateFrom {U | Cell T A U}

theorem field_le (T : Slice Ω) (A : Set ℚ) : field T A ≤ m :=
  MeasurableSpace.generateFrom_le (fun _ h => Cell.measurable h)

theorem Cell.visible (hu : Cell T A U) : MeasurableSet[field T A] U :=
  MeasurableSpace.measurableSet_generateFrom hu

theorem visible_time (T : Slice Ω) (A : Set ℚ) : Measurable[field T A] T.time := by
  apply measurable_of_Iic
  intro x
  have he : T.time ⁻¹' Set.Iic x = base T x ∅ := by ext; simp [base]
  rw [he]
  exact (Cell.start ..).visible

theorem visible_res (T : Slice Ω) (A : Set ℚ) (l : ℕ) : Measurable[field T A] (T.res l) := by
  apply @measurable_to_countable' ℕ Ω _ _ (field T A) _
  intro x
  have he : T.res l ⁻¹' {x} = base T T.hi {(l,x)} := by
    ext y
    simp [base,(T.range y).2]
  rw [he]
  exact (Cell.start ..).visible

theorem visible_letter (T : Slice Ω) (hq : q ∈ A) : Measurable[field T A] (T.letter q) := by
  have hp (b : Bool) : Measurable[field T A] (fun y => part b (T.letter q y)) := by
    apply measurable_of_Iio
    intro x
    have h := Cell.step (Cell.full T A) hq b x
    rw [Set.inter_univ] at h
    exact h.visible
  have h₁ := Complex.continuous_ofReal.measurable.comp (hp false)
  have h₂ := Complex.continuous_ofReal.measurable.comp (hp true)
  have he : T.letter q = fun y => ((T.letter q y).re:ℂ) +
      ((T.letter q y).im:ℂ)*Complex.I := funext fun y => (Complex.re_add_im _).symm
  rw [he]
  exact h₁.add (h₂.mul_const _)

theorem field_minimal {Ω : Type*} {n : MeasurableSpace Ω} [m : MeasurableSpace Ω] {T : Slice Ω}
    (ht : Measurable[n] T.time) (hr : ∀ l, Measurable[n] (T.res l))
    (hl : ∀ q ∈ A, Measurable[n] (T.letter q)) :
    field T A ≤ n := by
  apply MeasurableSpace.generateFrom_le
  intro U h
  change Cell T A U at h
  induction h with
  | start a D =>
    have he : base T a D = {y | T.time y ≤ a} ∩ ⋂ d ∈ D, {y | T.res d.1 y = d.2} := by
      ext; simp [base]
    rw [he]
    exact (measurableSet_le ht measurable_const).inter
      (MeasurableSet.biInter D.finite_toSet.countable fun d _ =>
        measurableSet_eq_fun (hr d.1) measurable_const)
  | @step _ _ q hq b a ih =>
    have hp : Measurable[n] (fun y => part b (T.letter q y)) := by
      cases b
      · exact (hl q hq).re
      · exact (hl q hq).im
    exact (measurableSet_lt hp measurable_const).inter ih

theorem field_mono (T : Slice Ω) (hab : A ⊆ B) : field T A ≤ field T B :=
  field_minimal (visible_time ..) (visible_res T B) (fun _ h => visible_letter _ (hab h))

theorem cells_zero (hf : Integrable f μ) (h : ∀ U, Cell T A U → (∫ y in U, f y ∂μ) = 0)
    (hu : MeasurableSet[field T A] U) : (∫ y in U, f y ∂μ) = 0 := by
  have hp : IsPiSystem {U | Cell T A U} := fun _ hu _ hv _ => Cell.inter hu hv
  have hz : (∫ y, f y ∂μ) = 0 := by simpa using h _ (Cell.full T A)
  refine MeasurableSpace.induction_on_inter (m:=field T A)
    (C:=fun S _ => (∫ y in S, f y ∂μ) = 0) rfl hp (by simp) h ?_ ?_ U hu
  · intro S hs ih
    rw [setIntegral_compl (field_le T A S hs) hf,ih,hz,sub_zero]
  · intro S hd hs ih
    rw [integral_iUnion (fun i => field_le T A _ (hs i)) hd hf.integrableOn]
    simp [ih]

theorem conditional_zero [IsFiniteMeasure μ] (hf : Integrable f μ)
    (h : ∀ U, MeasurableSet[field T A] U → (∫ y in U, f y ∂μ) = 0) :
    μ[f | field T A] =ᵐ[μ] 0 := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (field_le T A) hf
    (fun _ _ _ => integrable_zero _ _ _) ?_ aestronglyMeasurable_zero
  intro S hs _
  simp [h S hs]

end LimitLaw

end
end AffineElliott
end
