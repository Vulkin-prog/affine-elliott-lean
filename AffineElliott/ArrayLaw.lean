module

public import AffineElliott.ExteriorTests

/-! # The logarithmic cylinder limit of a complex array -/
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
open ErdosGRH
open Chowla (Signal)
variable {X : ℕ → ℝ} {s : ℕ → Signal} {d : ℕ → ℕ → ℂ}

def mask (D : Tests) (n : ℕ) : ℂ :=
  if ∀ e ∈ D, n % (e.1+1) = e.2 then 1 else 0

theorem mask_period (D : Tests) : ∃ M : ℕ, 0 < M ∧ Weight M (mask D) := by
  let M := ∏ e ∈ D, (e.1 + 1)
  refine ⟨M,prod_pos (fun _ _ => Nat.succ_pos _),?_,?_⟩
  · intro n
    have he (e) (he : e ∈ D) : (n+M) % (e.1+1) = n % (e.1+1) := by
      have h : e.1+1 ∣ M := dvd_prod_of_mem (fun d => d.1+1) he
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h,Nat.add_zero,Nat.mod_mod]
    unfold mask
    congr 1
    apply propext
    exact forall_congr' (fun e => forall_congr' fun h => by rw [he e h])
  · intro n
    unfold mask
    split <;> simp

/-- Cylinder formulation of the subsequential limit on (lo,hi].
Each complex coordinate can occur repeatedly with either orientation.
No moments have been assigned prescribed values. -/
def IsLimit (μ : Measure Ω) (T : Slice Ω) (X : ℕ → ℝ) (s : ℕ → Signal) (d : ℕ → ℕ → ℂ) :=
  ∀ (a : ℝ), T.lo ≤ a → a ≤ T.hi → ∀ (D : Tests) {k : ℕ} (j : Fin k → ℚ)
    (c : Fin k → Bool), Tendsto (fun i =>
      logSum (fun n => mask D n * monomial j c (sample (s i) (d i) n))
        ⌊T.lo*X i⌋₊ ⌊a*X i⌋₊) atTop (𝓝 (∫ y in base T a D, product T j c y ∂μ))

/-- The base only uses a finite list of congruences at a time.
Intersections of arbitrary moduli therefore require no choice of a
distinguished common quotient in the definition of the law. -/
theorem base_vanishes [IsFiniteMeasure μ] (hGRH : DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X s) (hd : ∀ i n, 0 < n → ‖d i n‖ = 1)
    (h : IsLimit μ T X s d) (q : ℚ) (a : ℝ) (D : Tests) :
    Vanishes (μ.restrict (base T a D)) T {q}ᶜ (T.letter q) := by
  refine ⟨(coord_int T q).restrict,?_⟩
  intro k j hj c
  by_cases ha : T.lo ≤ a
  · let b := min a T.hi
    have he : base T a D = base T b D := by
      ext y
      simp [base,b,(T.range y).2]
    rw [he]
    have hg := h b (le_min ha T.ordered) (min_le_right ..) D (Fin.cons q j) (Fin.cons false c)
    obtain ⟨M,hM,hD⟩ := mask_period D
    have hz := log_sample hGRH hs hd (q:=q) (j:=j) (fun r => hj r) c hM (w:=fun _ => mask D)
      (fun _ => hD) T.pos (le_min ha T.ordered)
    simp only [prod_cons,turn,Bool.false_eq_true,ite_false] at hg
    apply tendsto_nhds_unique hg
    refine hz.congr' (Eventually.of_forall fun i => ?_)
    unfold logSum
    refine sum_congr rfl fun n _ => ?_
    simp [entry,monomial,Fin.prod_univ_succ,turn,mul_assoc]
  · have he : base T a D = ∅ := Set.eq_empty_of_forall_notMem fun y hy =>
      ha ((T.range y).1.le.trans hy.1)
    rw [he]
    simp

def Centered (μ : Measure Ω) (T : Slice Ω) :=
  ∀ q : ℚ, ∀ U, MeasurableSet[field T {q}ᶜ] U → (∫ y in U, T.letter q y ∂μ) = 0

/-- No use of recovery or of the weighted nilsequence estimate.
Propositions 2.1 and 2.2 were proved independently of this complex law. -/
theorem centered [IsFiniteMeasure μ] (hGRH : DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X s) (hd : ∀ i n, 0 < n → ‖d i n‖ = 1)
    (h : IsLimit μ T X s d) : Centered μ T := by
  intro q U hU
  exact base_to_field (coord_int T q) (base_vanishes hGRH hs hd h q) hU

end LimitLaw

end
end AffineElliott
end
