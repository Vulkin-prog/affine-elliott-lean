module

public import AffineElliott.FilteredAxis

/-! # A polynomially priced filtered rational and slow decomposition -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Slicing
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open Chowla.StepDrop Chowla.Subdirect BCHCoordinates.Frame LastBlock PowerPhase
open scoped TensorProduct BigOperators
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d} {w : Fin d → ℕ} {H p : ℝ}
variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {T : D.Niltest wt}

theorem axis_of_found {N : ℕ} (hp : 1 ≤ p) (hH : 0 < H)
    (hn : exp (-p)*H ≤ N)
    (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    (h : found T 1 N p) : Nonempty (Axis D w T.orbit H ((liftCost s:ℝ)*p)) := by
  obtain ⟨χ,hχ,hhor,hf,hs⟩ := h
  obtain ⟨i,hi,hmax⟩ := pivot hχ D w
  obtain ⟨b,hb,hb'⟩ := hf i
  have hne : b ≠ 0 := by rintro rfl; simp [hb] at hi
  have hne' : (b:ℝ) ≠ 0 := by exact_mod_cast hne
  let m := mult s * b.natAbs
  let x (j : ℕ) := realForm χ (term T.orbit j) / (b:ℝ)
  let z (j : ℕ) := round ((m:ℝ) * x j)
  let a (j : ℕ) := x j - (z j:ℝ) / m
  have hv (j : ℕ) (hj : w i < j) : a j = 0 ∧ z j = 0 := by
    have hz := above_pivot D w hw hmax hj _ (term_mem T.orbit j)
    simp [a,x,z,hz]
  have hp' := zero_le_one.trans hp
  have hp'' := le_mul_of_one_le_left hp' (liftCost_one s)
  refine ⟨⟨hw,χ,hhor,?_,i,hi,hmax,m,Nat.mul_pos (mult_pos s) (Int.natAbs_pos.mpr hne),
    ?_,z,a,?_,hv,?_⟩⟩
  · intro j
    obtain ⟨c,hc,hc'⟩ := hf j
    rw [hc]
    exact (int_height hp' hc').trans hp''
  · have hm : Height p (mult s) (mult s) := Height.bound hp le_rfl
    have hc : Height p 1 b.natAbs := by simpa [Height] using hb'
    exact (hm.mul hc).mono hp' (by unfold liftCost;omega)
  · intro j
    rcases le_or_gt j (w i) with hj|hj
    · exact approx_coordinate hp hH hn hs hne j (hj.trans (degree_le D w hw i))
    · rw [(hv _ hj).1,abs_zero,zero_mul]
      exact (exp_pos _).le
  · intro j
    rw [hb,Rat.cast_intCast,show a j + (z j:ℝ) / m = x j from sub_add_cancel ..]
    exact (mul_div_cancel₀ _ hne').symm

def axisCost (s d C : ℕ) : ℝ := (liftCost s:ℝ) * ((gridCost s d + rate s d C : ℕ):ℝ)

theorem axisCost_one (s d C : ℕ) : 1 ≤ axisCost s d C := by
  refine one_le_mul_of_one_le_of_one_le (liftCost_one s) ?_
  exact_mod_cast (show 1 ≤ gridCost s d + rate s d C by unfold gridCost;omega)

theorem axis_of_bias (hs : 2 ≤ s) (hd : 1 ≤ d) {C : ℕ}
    (ht : ∀ deg : Fin d → ℕ, (∀ r, 1 ≤ deg r ∧ deg r ≤ s) → Monotone deg →
      QuotientGroup.CoordDichotomyForDeg s d deg C)
    (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    {N : ℕ} (hp : 1 ≤ p) (hT : T.ComplexityLE p) (hH : 0 < H)
    (hn : exp (-p)*H ≤ N) (hb : Bias D T 0 1 N p) (ha : ¬ Avoids D T ⊤) :
    Nonempty (Axis D w T.orbit H (axisCost s d C * p)) := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (fun h => by
    rw [h,Nat.cast_zero] at hn; exact (not_lt_of_ge hn) (by positivity))
  have h₁ := obstruction hs hd ht hw T hp hT hN hb ha
  have h₂ : 1 ≤ ((gridCost s d + rate s d C : ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ gridCost s d + rate s d C by unfold gridCost;omega)
  have h₃ := le_mul_of_one_le_left (zero_le_one.trans hp) h₂
  rw [axisCost,mul_assoc]
  exact axis_of_found (hp.trans h₃) hH
    ((mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg h₃)) hH.le).trans hn) hw h₁

end Slicing

end
end AffineElliott
end
