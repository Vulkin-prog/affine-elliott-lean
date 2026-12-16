module

public import AffineElliott.MalcevTest
public import AffineElliott.UniformPower

/-! # One exponent for all the second-kind tests up to the dimension bound -/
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
open Chowla.Levels (Word)
open scoped NNReal
variable {u r m : ℕ} {T : ℝ} {f : Word}

open Standard
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

theorem native (k d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : Type) [LieRing L] [LieAlgebra ℚ L] (e : Basis (Fin d) ℚ L)
      (r : ℕ) (T : ℝ) (u : ℕ) (f : Word), exp 1 ≤ T → TestOn e k r T u f →
      ∃ G : Geometry (step k d) d, NativeTest G r (C*log T) u f := by
  obtain ⟨A,ha,hl⟩ := small_expansion d
  have hC := cost_one k d ha
  refine ⟨testCost k d A,hC,?_⟩
  intro L _ _ e r T u f hT ht
  have ht' := (exp_pos _).trans_le hT
  have hp : 1 ≤ log T := (le_log_iff_exp_le ht').mpr hT
  obtain ⟨he,hc,P,F,hP,hb,hF,hR,l,b,q,hu,hlb,hbr,hq,hq',ψ,hψ,hψ',hf⟩ := ht
  obtain ⟨D,hed,hs,hD⟩ := cover k he hp hc
  subst e
  obtain ⟨τ,hadd,hsmul,ht2,_⟩ :=
    exists_realification_topology_of_grid D.basis D.lattice D.grid D.grid_pos D.outer_grid
  obtain ⟨S,hS,hn,hev⟩ := hs.sample hp ha hl hc hD P hP hb
    (by rw [exp_log ht']; exact hF) hR
  let G : Geometry (step k d) d := { L := L, model := D }
  have he' : T ≤ exp (testCost k d A*log T) := by
    conv_lhs => rw [←exp_log ht']
    exact exp_le_exp.mpr (le_mul_of_one_le_left (zero_le_one.trans hp) hC)
  refine ⟨G,S,hS,hn,l,b,q,hu,hlb,hbr,hq,hq'.trans he',ψ,hψ,hψ',?_⟩
  intro n
  rw [hf,hev n]

/-- Padding the allowed polynomial degree handles all dimensions with one
filtration length. The original dimension of the model is preserved. -/
theorem pad {d m : ℕ} (k : ℕ) (hd : d ≤ m) :
    ∃ K : ℕ, k ≤ K ∧ step K d = step k m := by
  let B := (k+1)*2^(m-d)
  have hb : k+1 ≤ B := le_mul_of_one_le_right (by omega) (Nat.one_le_of_lt (by positivity))
  refine ⟨B-1,by omega,?_⟩
  rw [step,step,Nat.sub_add_cancel (by omega)]
  unfold B
  rw [mul_assoc,←pow_add,show m-d+(d+1) = m+1 by omega]

theorem transfer (k m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : ℕ) (T : ℝ) (u : ℕ) (f : Word),
      exp 1 ≤ T → Test k m r T u f → Varies (step k m) m r (C*log T) u f := by
  have aux (i : Fin (m+1)) :
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : Type) [LieRing L] [LieAlgebra ℚ L]
        (e : Basis (Fin i.val) ℚ L) (r : ℕ) (T : ℝ) (u : ℕ) (f : Word),
        exp 1 ≤ T → TestOn e k r T u f →
        ∃ G : Geometry (step k m) i.val, NativeTest G r (C*log T) u f := by
    obtain ⟨K,hK,hstep⟩ := pad k (Nat.le_of_lt_succ i.isLt)
    obtain ⟨C,hC,he⟩ := native K i.val
    rw [hstep] at he
    exact ⟨C,hC,fun L _ _ e r T u f ht hf => he L e r T u f ht (hf.degree hK)⟩
  choose C hC hc using aux
  obtain ⟨A,hA⟩ := (Set.finite_range C).bddAbove
  have hu (i : Fin (m+1)) := hA (Set.mem_range_self i)
  refine ⟨A,(hC 0).trans (hu 0),?_⟩
  rintro r T u f ht ⟨d,hd,L,hL,hA',e,he⟩
  let i : Fin (m+1) := ⟨d,Nat.lt_succ_of_le hd⟩
  obtain ⟨G,S,hS⟩ := hc i L e r T u f ht he
  exact ⟨d,hd,G,S,hS.mono (mul_le_mul_of_nonneg_right (hu i)
    (log_nonneg ((one_le_exp_iff.mpr zero_le_one).trans ht)))⟩

end Malcev

end
end AffineElliott
end
