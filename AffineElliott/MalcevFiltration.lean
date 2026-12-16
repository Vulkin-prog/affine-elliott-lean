module

public import AffineElliott.FrameHeight

/-! # A filtration for arbitrary polynomial logarithmic coordinates -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Malcev
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open BCHCoordinates QuotientGroup LastBlock
open scoped TensorProduct BigOperators
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d k : ℕ}
  {e : Basis (Fin d) ℚ L} {p : ℝ}

/-- Only the flag condition in the input basis is needed. -/
def Flag (e : Basis (Fin d) ℚ L) : Prop :=
  ∀ i j r : Fin d, r ≤ max i j → lieStructureConstants e i j r = 0

def weight (k : ℕ) (i : Fin d) : ℕ := (k+1)*2^i.val
def step (k d : ℕ) : ℕ := (k+1)*2^(d+1)

theorem step_two (k d : ℕ) : 2 ≤ step k d := by
  unfold step
  rw [pow_succ,←mul_assoc]
  exact le_mul_of_one_le_left (by decide) (Nat.one_le_of_lt (by positivity))

theorem weight_mono (k d : ℕ) : Monotone (@weight d k) := by
  intro i j hij
  unfold weight
  gcongr
  exact (show i.val ≤ j.val from hij)

theorem weight_bounds (k : ℕ) (i : Fin d) : k+1 ≤ weight k i ∧ weight k i ≤ step k d := by
  unfold weight step
  exact ⟨le_mul_of_one_le_right (by omega) (Nat.one_le_of_lt (by positivity)),
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem Flag.weights (he : Flag e) (k : ℕ) (i j r : Fin d)
    (h : lieStructureConstants e i j r ≠ 0) :
    weight k i + weight k j ≤ weight k r := by
  have hr : max i j < r := lt_of_not_ge (fun hh => h (he i j r hh))
  apply (Nat.add_le_add (weight_mono k d (le_max_left i j))
    (weight_mono k d (le_max_right i j))).trans
  unfold weight
  rw [←mul_two,mul_assoc,←pow_succ]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (show (max i j).val+1 ≤ r.val from hr))

def Flag.filtration (he : Flag e) (k : ℕ) : NilpotentLieFiltration L (step k d) where
  layer r := Submodule.span ℚ (e '' {i | r ≤ weight k i})
  antitone := by
    intro i j hij
    exact Submodule.span_mono (Set.image_mono (fun _ h => hij.trans h))
  one_eq_top := by
    have h : {i : Fin d | 1 ≤ weight k i} = Set.univ :=
      Set.eq_univ_of_forall fun i => (show 1 ≤ k+1 by omega).trans (weight_bounds k i).1
    rw [h,Set.image_univ,e.span_eq]
  terminal := by
    have h : {i : Fin d | step k d+1 ≤ weight k i} = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun i => Nat.not_lt_of_ge (weight_bounds k i).2
    rw [h,Set.image_empty,Submodule.span_empty]
  lie_mem := by
    intro u v x y hx hy
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem x y hx hy =>
      obtain ⟨i,hi,rfl⟩ := hx
      obtain ⟨j,hj,rfl⟩ := hy
      rw [e.mem_span_image]
      intro r hr
      rw [Finset.mem_coe,Finsupp.mem_support_iff] at hr
      exact (Nat.add_le_add hi hj).trans (he.weights k i j r hr)
    | zero_left y _ => rw [zero_lie]; exact Submodule.zero_mem _
    | zero_right x _ => rw [lie_zero]; exact Submodule.zero_mem _
    | add_left x y z _ _ _ hx hy => rw [add_lie]; exact Submodule.add_mem _ hx hy
    | add_right x y z _ _ _ hx hy => rw [lie_add]; exact Submodule.add_mem _ hx hy
    | smul_left c x y _ _ h => rw [smul_lie]; exact Submodule.smul_mem _ c h
    | smul_right c x y _ _ h => rw [lie_smul]; exact Submodule.smul_mem _ c h

theorem layer_basis (e : Basis (Fin d) ℚ L) (t : Set (Fin d)) (V : Submodule ℚ L)
    (hv : V = Submodule.span ℚ (e '' t)) :
    ∃ b : Basis (Fin (finrank ℚ V)) ℚ V, ∀ j, ∃ i : Fin d, (b j : L) = e i := by
  subst V
  have him : Set.range (e ∘ (Subtype.val : t → Fin d)) = e '' t := by
    rw [Set.range_comp,Subtype.range_coe]
  rw [←him]
  let b := Basis.span (e.linearIndependent.comp (Subtype.val : t → Fin d) Subtype.val_injective)
  let f := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  refine ⟨b.reindex f,fun j => ⟨(f.symm j).val,?_⟩⟩
  rw [Basis.reindex_apply]
  exact Basis.coe_span_apply _ _

end Malcev

end
end AffineElliott
end
