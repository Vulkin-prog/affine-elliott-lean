module

public import AffineElliott.IntegralGrids

/-! # Isolating polynomial degrees in a common horizontal approximation -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla.PrimeTwist.Spectrum
namespace FH
variable {ι κ : Type*} {s : ℕ} {H H' : ι → ℝ} {f g : ι → ℝ → ℝ}

/-- An integral inverse up to one fixed positive scalar. -/
theorem isolation (s : ℕ) (j : Fin (s+1)) :
    ∃ (m : ℕ) (W : Fin (s+1) → ℤ), 0 < m ∧
      ∀ i : Fin (s+1), (∑ k : Fin (s+1), (W k:ℝ) * (k.val:ℝ)^i.val) =
        if j = i then (m:ℝ) else 0 := by
  let V := Matrix.vandermonde (fun k : Fin (s+1) => (k.val:ℤ))
  have hv : V.det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (fun i k he => Fin.ext (Int.natCast_inj.mp he))
  let W := fun k => V.det * V.adjugate j k
  refine ⟨V.det.natAbs*V.det.natAbs,W, Nat.mul_pos (Int.natAbs_pos.mpr hv)
    (Int.natAbs_pos.mpr hv),fun i => ?_⟩
  have h : ∑ k : Fin (s+1), W k * (k.val:ℤ)^i.val =
      if j = i then ((V.det.natAbs*V.det.natAbs:ℕ):ℤ) else 0 := by
    have hh : (V.adjugate * V) j i = (V.det • (1:Matrix _ _ ℤ)) j i := by rw [Matrix.adjugate_mul]
    rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] at hh
    rw [Int.natAbs_mul_self]
    change ∑ k, (V.det * V.adjugate j k) * V k i = _
    simp only [mul_assoc,← mul_sum,hh]
    split <;> simp
  have ht := congrArg (Int.cast : ℤ → ℝ) h
  simpa only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,apply_ite Int.cast,
    Int.cast_zero] using ht

theorem Gridded.isolate (j : Fin (s+1)) (hH : ∀ i, 0 ≤ H i) {a : ι → ℕ → ℝ}
    (hf : Gridded s (fun i => s * H i) (fun i => coeffEval s (a i))) :
    Gridded s H (fun i t => a i j.val * t^j.val) := by
  obtain ⟨m,W,hm,hW⟩ := isolation s j
  apply Gridded.cancel m hm
  have hg (k : Fin (s+1)) :
      Gridded s H (fun i t => (W k:ℝ) * coeffEval s (a i) (k.val*t)) :=
    (hf.dilate k.val (fun i => mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)) (hH i))).integral _
  refine (gridded_sum univ (g:=fun k i t =>
    (W k:ℝ)*coeffEval s (a i) (k.val*t)) (fun k _ => hg k)).congr fun i t => ?_
  simp only [coeffEval,← Fin.sum_univ_eq_sum_range,mul_sum,mul_pow]
  rw [sum_comm]
  calc
    _ = ∑ l : Fin (s+1), (∑ k : Fin (s+1), (W k:ℝ)*(k.val:ℝ)^l.val) *
        (a i l.val*t^l.val) := by
      refine sum_congr rfl fun l _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun k _ => by ring
    _ = _ := by simp [hW,ite_mul]

theorem gridded_polynomial (s : ℕ) (hH : ∀ i, 0 ≤ H i) {a : ι → ℕ → ℝ}
    (ha : ∀ j, 0 < j → j ≤ s → ∃ b : ι → ℕ → ℝ,
      (∀ i, b i j = a i j) ∧ Gridded s (fun i => s * H i) (fun i => coeffEval s (b i))) :
    Gridded s H (fun i => coeffEval s (a i)) := by
  unfold coeffEval
  refine gridded_sum (g:=fun j i t => a i j * t^j) _ fun j hj => ?_
  rcases j.eq_zero_or_pos with rfl|hj'
  · simpa only [pow_zero,mul_one] using gridded_const s H (fun i => a i 0)
  obtain ⟨b,he,hb⟩ := ha j hj' (Nat.le_of_lt_succ (mem_range.mp hj))
  exact (hb.isolate ⟨j,mem_range.mp hj⟩ hH).congr (fun i _ => by simp [he])

end FH

end
end AffineElliott
end
