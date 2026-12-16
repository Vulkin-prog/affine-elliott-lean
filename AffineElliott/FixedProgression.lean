module

public import AffineElliott.LinearCriterion
public import Chowla.StepDrop.Progression

/-! # From centered intervals to arbitrary progressions and the zero-dimensional case -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Slicing
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open Chowla.StepDrop LastBlock
open scoped TensorProduct BigOperators
variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d} {w : Fin d → ℕ} {H p : ℝ}
variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {T : D.Niltest wt}

def Progress (s d : ℕ) (C : ℝ) : Prop :=
  ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ),
    (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
    ∀ (T : D.Niltest wt) (a : ℤ) (q n : ℕ) (p H : ℝ),
    1 ≤ p → T.ComplexityLE p → exp (C*p) ≤ H →
    |(a:ℝ)| ≤ exp p*H → 0 < q → (q:ℝ) ≤ exp p →
    exp (-p)*H ≤ n → (n:ℝ) ≤ exp p*H → Bias D T a q n p →
    Conclusion D T H (C*p)

def Interval (s d : ℕ) (C : ℝ) : Prop :=
  ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ),
    (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
    ∀ (T : D.Niltest wt) (n : ℕ) (p H : ℝ),
    1 ≤ p → T.ComplexityLE p → exp (C*p) ≤ H →
    exp (-p)*H ≤ n → (n:ℝ) ≤ exp p*H → Bias D T 0 1 n p →
    Conclusion D T H (C*p)

theorem Progress.mono {C C' : ℝ} (h : Progress s d C) (hle : C ≤ C') :
    Progress s d C' := by
  intro L _ _ _ _ _ _ D w hw T a q n p H hp ht hh ha hq hq' hn hn' hb
  have he := mul_le_mul_of_nonneg_right hle (zero_le_one.trans hp)
  exact (h D w hw T a q n p H hp ht ((exp_le_exp.mpr he).trans hh) ha hq hq' hn hn' hb).mono
    D ((exp_pos _).trans_le hh) he

theorem Progress.linear {C : ℝ} (h : Progress s d C) : LinearCriterion s d C := by
  intro L _ _ _ _ _ _ D w hw T q n p H hp ht hh hq hq' hn hn' hb
  have hH := (exp_pos _).trans_le hh
  exact h D w hw T 0 q n p H hp ht hh (by rw [Int.cast_zero,abs_zero];positivity)
    hq hq' hn hn' hb

theorem progress_interval {C : ℝ} (hc : 1 ≤ C) (h : Interval s d C) :
    ∃ R : ℝ, 1 ≤ R ∧ Progress s d R := by
  let R := ((s:ℝ)+1)*(C+2)
  have hcr : C ≤ R := by unfold R; nlinarith [Nat.cast_nonneg (α:=ℝ) s]
  refine ⟨R,hc.trans hcr,?_⟩
  intro L _ _ _ _ _ _ D w hw T a q n p H hp ht hh ha hq hq' hn hn' hb
  have hpr := mul_le_mul_of_nonneg_right hcr (zero_le_one.trans hp)
  have hpc := le_mul_of_one_le_left (zero_le_one.trans hp) hc
  have hH := (exp_pos _).trans_le hh
  have hB : Bias D (restrict D T a q) 0 1 n p := by
    simpa only [Bias,Nat.cast_one,one_mul,zero_add,restrict_eval] using
      (show exp (-p) ≤ ‖𝔼 i ∈ range n, (restrict D T a q).eval (fun _ => i)‖ from
        by simp only [restrict_eval]; exact hb)
  obtain ⟨J,hJ,hz,hg⟩ := h D w hw (restrict D T a q) n p H hp ht ((exp_le_exp.mpr hpr).trans hh) hn hn' hB
  have hae := ha.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hpc) hH.le)
  have hqe := hq'.trans (exp_le_exp.mpr hpc)
  have he : Split D (pull D.filtration.realification a q (traj D T)) J H (C*p) := hg
  have cost : ((s:ℝ)+1)*(C*p+2) ≤ R*p := by
    unfold R
    rw [mul_assoc,add_mul C 2 p]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact ⟨J,hJ.mono D hpr,hz,(he.back D (by positivity) hH hae hq hqe).mono D hH cost⟩

theorem full_space (hp : 0 ≤ p) (hH : 0 < H) (hD : D.GeometryComplexityLE p)
    (ha : Avoids D T ⊤) : Conclusion D T H p := by
  refine ⟨⊤,⟨D.basis,D.basis.span_eq,?_⟩,ha,(split_iff D).mpr
    ⟨1,traj D T,1,by simp,?_,?_⟩⟩
  · intro i j
    by_cases h : i = j <;> simp [h,rationalLogHeight,hp]
  · have h := outer_lattice D hD hH 1 D.realLattice.one_mem
    rw [map_one] at h
    exact h
  · intro α
    change _ ∈ (⊤ : Submodule ℚ L).baseChange ℝ
    rw [Submodule.baseChange_top]
    exact Submodule.mem_top

theorem interval_zero (s : ℕ) : Interval s 0 1 := by
  intro L _ _ _ _ _ _ D w hw T n p H hp ht hh hn hn' hb
  have hnonzero : ∃ x, T.observable x ≠ 0 := by
    by_contra! h
    unfold Bias at hb
    simp only [Niltest.eval,h,expect,sum_const_zero,smul_zero,norm_zero] at hb
    exact (exp_pos _).not_ge hb
  rw [one_mul]
  refine full_space (zero_le_one.trans hp) ((exp_pos _).trans_le hh) ht.1 ?_
  intro z _ _ u hu
  have hz : z = 1 := by
    apply NilpotentLieBCHGroup.ext
    apply (D.basis.baseChange ℝ).equivFun.injective
    funext i
    exact Fin.elim0 i
  obtain ⟨x,hx⟩ := hnonzero
  have h := hu x
  rw [hz,one_smul] at h
  exact mul_right_cancel₀ hx (h.symm.trans (one_mul _).symm)

end Slicing

end
end AffineElliott
end
