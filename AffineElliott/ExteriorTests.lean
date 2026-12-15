module

public import AffineElliott.LawFields

/-! # Extending cylinder moments to the exterior sigma algebra -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LimitLaw
open MeasureTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {T : Slice Ω} {A B : Set ℚ} {U V : Set Ω} {q : ℚ} {k : ℕ}
  {j : Fin k → ℚ} {c : Fin k → Bool} {f : Ω → ℂ}

def product (T : Slice Ω) (j : Fin k → ℚ) (c : Fin k → Bool) (y : Ω) :=
  monomial j c (fun q => T.letter q y)

theorem prod_cons (T : Slice Ω) (q : ℚ) (b : Bool) (j : Fin k → ℚ) (c : Fin k → Bool)
    (y : Ω) : product T (Fin.cons q j) (Fin.cons b c) y =
      turn b (T.letter q y) * product T j c y := by
  simp [product,monomial,Fin.prod_univ_succ]

theorem prod_bound (T : Slice Ω) (j : Fin k → ℚ) (c : Fin k → Bool) (y : Ω) :
    ‖product T j c y‖ ≤ 1 := by
  unfold product monomial
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun r _ => by
    rw [norm_turn]; exact T.disk ..

theorem measurable_turn {g : Ω → ℂ} (hg : Measurable g) (b : Bool) :
    Measurable (fun y => turn b (g y)) := by
  cases b
  · exact hg
  · exact Complex.continuous_conj.measurable.comp hg

theorem measurable_product (T : Slice Ω) (j : Fin k → ℚ) (c : Fin k → Bool) :
    Measurable (product T j c) :=
  univ.measurable_prod (f:=fun r y => turn (c r) (T.letter (j r) y))
    (fun _ _ => measurable_turn (T.coord _) _)

theorem prod_int (hf : Integrable f μ) (T : Slice Ω) (j : Fin k → ℚ) (c : Fin k → Bool) :
    Integrable (fun y => f y * product T j c y) μ :=
  hf.mul_bdd (measurable_product T j c).aestronglyMeasurable
    (Eventually.of_forall (prod_bound T j c))

theorem coord_int [IsFiniteMeasure μ] (T : Slice Ω) (q : ℚ) :
    Integrable (T.letter q) μ :=
  (integrable_const (μ:=μ) (1:ℝ)).mono' (T.coord q).aestronglyMeasurable
    (Eventually.of_forall (T.disk q))

/-- All powers of the same coordinate are allowed among the tests. -/
def Vanishes (μ : Measure Ω) (T : Slice Ω) (A : Set ℚ) (f : Ω → ℂ) :=
  Integrable f μ ∧ ∀ {k : ℕ} (j : Fin k → ℚ), (∀ r, j r ∈ A) → ∀ c,
    (∫ y, f y * product T j c y ∂μ) = 0

theorem Vanishes.zero (h : Vanishes μ T A f) : (∫ y, f y ∂μ) = 0 := by
  simpa [product,monomial] using
    h.2 (k:=0) Fin.elim0 (fun r => Fin.elim0 r) Fin.elim0

theorem Vanishes.times (h : Vanishes μ T A f) (hq : q ∈ A) (b : Bool) :
    Vanishes μ T A (fun y => f y * turn b (T.letter q y)) := by
  constructor
  · apply h.1.mul_bdd (c:=1) (measurable_turn (T.coord q) b).aestronglyMeasurable
    filter_upwards with y
    rw [norm_turn]
    exact T.disk ..
  · intro k j hj c
    have hc : ∀ r, (Fin.cons q j : Fin (k+1) → ℚ) r ∈ A := by
      intro r
      cases r using Fin.cases with
      | zero => simpa using hq
      | succ r => simpa using hj r
    simpa only [prod_cons,mul_assoc] using h.2 (Fin.cons q j) hc (Fin.cons b c)

theorem Vanishes.linear {g : Ω → ℂ} (h : Vanishes μ T A f) (h' : Vanishes μ T A g)
    (a b : ℂ) : Vanishes μ T A (fun y => a*f y + b*g y) := by
  refine ⟨(h.1.const_mul _).add (h'.1.const_mul _),?_⟩
  intro k j hj c
  simp only [add_mul,mul_assoc]
  rw [integral_add ((prod_int h.1 T j c).const_mul a) ((prod_int h'.1 T j c).const_mul b),
    integral_const_mul,integral_const_mul,h.2 j hj c,h'.2 j hj c]
  ring

theorem Vanishes.times_part (h : Vanishes μ T A f) (hq : q ∈ A) (b : Bool) :
    Vanishes μ T A (fun y => f y * (part b (T.letter q y):ℂ)) := by
  have h₀ := (h.times hq false).linear (h.times hq true)
  cases b
  · convert h₀ (1/2) (1/2) using 1
    funext y
    simp only [part,turn,ite_false,ite_true,Bool.false_eq_true,Complex.re_eq_add_conj]
    ring
  · convert h₀ (1/(2*Complex.I)) (-(1/(2*Complex.I))) using 1
    funext y
    simp only [part,turn,ite_false,ite_true,Bool.false_eq_true,Complex.im_eq_sub_conj]
    ring

theorem Vanishes.restrict (h : Vanishes μ T A f) (hq : q ∈ A) (b : Bool) (a : ℝ) :
    Vanishes (μ.restrict (cut T q b a)) T A f := by
  refine ⟨h.1.restrict,?_⟩
  intro k j hj c
  apply cut_zero (prod_int h.1 T j c) (measurable_part T q b) (part_bound T q b)
  have hh (n : ℕ) : Vanishes μ T A (fun y => f y * (part b (T.letter q y):ℂ)^n) := by
    induction n with
    | zero => simpa using h
    | succ n ih => simpa only [pow_succ,mul_assoc] using ih.times_part hq b
  intro n
  simpa only [mul_right_comm _ (product T j c _)] using (hh n).2 j hj c

theorem base_to_field (hf : Integrable f μ)
    (h : ∀ a D, Vanishes (μ.restrict (base T a D)) T A f)
    (hu : MeasurableSet[field T A] U) : (∫ y in U, f y ∂μ) = 0 := by
  refine cells_zero hf (fun S hs => Vanishes.zero (T:=T) (A:=A) ?_) hu
  induction hs with
  | start a D => exact h a D
  | step _ hq b a ih =>
    rw [← Measure.restrict_restrict (measurable_cut ..)]
    exact ih.restrict hq b a

end LimitLaw

end
end AffineElliott
end
