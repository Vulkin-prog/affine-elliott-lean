module

public import AffineElliott.MalcevTransfer

/-! # Integer Mal'cev words with bounded polynomial logarithms -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Malcev
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open BCHCoordinates QuotientGroup LastBlock
open scoped TensorProduct BigOperators
variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {d k : ℕ}
  {e : Basis (Fin d) ℚ L} {p : ℝ}

open Chowla Chowla.Terminal Chowla.Direct
open scoped NNReal
variable {m : ℕ} {T : ℝ} {w : ℤ → ℂ}

/-- No constraints on the coefficients of the polynomials, nor on the
degrees relative to a filtration. The group can vary with the test. -/
def WordOn (e : Basis (Fin d) ℚ L) (k : ℕ) (T : ℝ) (w : ℤ → ℂ) : Prop :=
  Flag e ∧ RationalAt e (log T) ∧
    ∃ (P : Fin d → Polynomial ℝ) (F : (Fin d → ℝ) → ℂ),
      (∀ i, (P i).natDegree ≤ k) ∧ (∀ x, ‖F x‖ ≤ 1) ∧
      IsLeftMalcevLip (coeff e) T F ∧ IsRightIntPeriodic (coeff e) F ∧
      ∀ n : ℤ, w n = F (pathInteger e P n)

def Word (k m : ℕ) (T : ℝ) (w : ℤ → ℂ) : Prop :=
  ∃ d ≤ m, ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℚ L) (e : Basis (Fin d) ℚ L),
    WordOn e k T w

theorem WordOn.degree (h : WordOn e k T w) {k' : ℕ} (hk : k ≤ k') :
    WordOn e k' T w := by
  obtain ⟨he,hc,P,F,hP,h⟩ := h
  exact ⟨he,hc,P,F,fun i => (hP i).trans hk,h⟩

open Standard
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

theorem native_fixed (k d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : Type) [LieRing L] [LieAlgebra ℚ L] (e : Basis (Fin d) ℚ L)
      (T : ℝ) (w : ℤ → ℂ), exp 1 ≤ T → WordOn e k T w → NativeWord (step k d) (C*log T) w := by
  obtain ⟨A,ha,hl⟩ := small_expansion d
  refine ⟨testCost k d A,cost_one k d ha,?_⟩
  intro L _ _ e T w hT hw
  have ht' := (exp_pos _).trans_le hT
  have hp : 1 ≤ log T := (le_log_iff_exp_le ht').mpr hT
  obtain ⟨he,hc,P,F,hP,hb,hF,hR,hf⟩ := hw
  obtain ⟨D,hed,hs,hD⟩ := cover k he hp hc
  subst e
  obtain ⟨τ,hadd,hsmul,ht2,_⟩ :=
    exists_realification_topology_of_grid D.basis D.lattice D.grid D.grid_pos D.outer_grid
  obtain ⟨S,hS,hn,hev⟩ := hs.sample_integer hp ha hl hc hD P hP hb
    (by rw [exp_log ht']; exact hF) hR
  let G : Geometry (step k d) d := { L := L, model := D }
  exact ⟨d,G,S,hS,hn,funext fun n => (hev n).trans (hf n).symm⟩

/-- One degree and complexity bound works simultaneously over the entire class,
including negative integer arguments. -/
theorem word_embedding (k m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ) (w : ℤ → ℂ),
      exp 1 ≤ T → Word k m T w → NativeWord (step k m) (C*log T) w := by
  have aux (i : Fin (m+1)) :
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : Type) [LieRing L] [LieAlgebra ℚ L]
        (e : Basis (Fin i.val) ℚ L) (T : ℝ) (w : ℤ → ℂ),
        exp 1 ≤ T → WordOn e k T w → NativeWord (step k m) (C*log T) w := by
    obtain ⟨K,hK,hstep⟩ := pad k (Nat.le_of_lt_succ i.isLt)
    obtain ⟨C,hC,he⟩ := native_fixed K i.val
    rw [hstep] at he
    exact ⟨C,hC,fun L _ _ e T w ht hw => he L e T w ht (hw.degree hK)⟩
  choose C hC hc using aux
  obtain ⟨A,hA⟩ := (Set.finite_range C).bddAbove
  have hu (i : Fin (m+1)) := hA (Set.mem_range_self i)
  refine ⟨A,(hC 0).trans (hu 0),?_⟩
  rintro T w ht ⟨d,hd,L,hL,hA',e,he⟩
  let i : Fin (m+1) := ⟨d,Nat.lt_succ_of_le hd⟩
  exact (hc i L e T w ht he).mono (mul_le_mul_of_nonneg_right (hu i)
    (log_nonneg ((one_le_exp_iff.mpr zero_le_one).trans ht)))

theorem uniform_word (k m : ℕ) (ht : exp 1 ≤ T) :
    ∃ j : ℕ, 1 ≤ j ∧ ∃ q : ℝ, 0 ≤ q ∧ ∀ w : ℤ → ℂ, Word k m T w → NativeWord j q w := by
  obtain ⟨C,hC,he⟩ := word_embedding k m
  exact ⟨step k m,by unfold step; exact Nat.one_le_of_lt (by positivity),C*log T,
    mul_nonneg (zero_le_one.trans hC) (log_nonneg ((one_le_exp_iff.mpr zero_le_one).trans ht)),
    fun w => he T w ht⟩

end Malcev

end
end AffineElliott
end
