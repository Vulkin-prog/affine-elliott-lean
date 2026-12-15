module

public import AffineElliott.ClassCharacters
public import AffineElliott.AffineGrid
public import AffineElliott.Cycle

/-! # From fixed residue prefixes to moving affine windows -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {X : ℕ → ℝ} {f w : ℕ → ℕ → ℂ} {a M : ℕ} {I : ℕ → Finset ℕ}

theorem ClassPrefixes.affine (h : ClassPrefixes X f) (hX : Tendsto X atTop atTop)
    (hf : ∀ i n, ‖f i n‖ ≤ 1) (ha : 0 < a) (b : ℤ) (hM : 0 < M)
    (hw : ∀ i, Weight M (w i)) (hI : ∀ i, InScale (X i) (I i)) :
    negligible X (fun i => ∑ n ∈ I i, w i n * f i (lin a b n)) := by
  obtain ⟨C,_,hg⟩ := grid_range hX hI ha b (fun _ : Fin 0 => 0)
  intro ε hε
  have hP := Nat.mul_pos ha hM
  have hP' : (0:ℝ) < ↑(a*M) := by exact_mod_cast hP
  let δ : ℝ := ε / (↑(a*M)*2)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [scale_positive hX hI ha b,hg,residue_grid hX hf (h _ hP) C hδ] with i hp hr hd
  rw [← progression_sum ha (hw i) hp (hI i).1]
  have hJ : leftCut a b (I i) ≤ rightCut a b (I i) := by
    by_cases he : (I i).Nonempty
    · rw [leftCut,rightCut,dite_eq_left he,dite_eq_left he]
      exact (Nat.sub_le _ _).trans (lin_mono _ _ ((I i).min'_le _ ((I i).max'_mem he)))
    simp [leftCut,rightCut,he]
  have hu : rightCut a b (I i) ≤ C * ⌊X i⌋₊ := by
    by_cases he : (I i).Nonempty
    · have hm := lin_mem hp ((I i).max'_mem he)
      have h₁ := (hr _ hm).1.2
      rw [rightCut,dite_eq_left he]
      exact h₁
    simp [rightCut,he]
  have hw' := progression_weight ha b (hw i)
  have he := residue_weighted hP hd hJ hu hw'.2 (fun _ _ _ _ e => periodic_eq hw'.1 e)
  simp_rw [mul_comm (progressionWeight _ _ _ _ _)]
  refine he.trans_eq ?_
  rw [← mul_assoc (2:ℝ),← mul_assoc,← mul_assoc,mul_div_cancel₀ _ (by positivity : (↑(a*M):ℝ)*2 ≠ 0)]

end
end AffineElliott
end
