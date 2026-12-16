module

public import AffineElliott.DividedWindows
public import AffineElliott.CommonTerminal
public import Chowla.Direct.Operations
public import Chowla.Abelian.Test

/-! # Restricting a terminal test to multiples preserves its geometry -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Terminal
open Chowla.Levels (Word)
open Chowla.Direct (Geometry)
variable {x : ℝ} {u p h v r l n : ℕ}

open OAI.Erdos3
open scoped TensorProduct
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff
variable {s d m : ℕ} {G : Geometry s d} {q : ℝ} {f : Word}

/-- An integer specialization of the substitution in
Chowla.Direct.NativeWord.rationalAffine, keeping the original geometry. -/
theorem rescale_niltest (T : Nil G) (p : ℕ) (ht : T.ComplexityLE q) :
    ∃ A : Nil G, A.ComplexityLE q ∧ A.normBound = T.normBound ∧
      ∀ n : ℕ, A.eval (fun _ => n) = T.eval (fun _ => (p*n:ℕ)) := by
  let F := G.model.filtration.realification
  let a (i : Unit) := MvPolynomial.C (p:ℚ) * MvPolynomial.X i
  have ha (i) : a i ∈ weightedSupportLE (fun _ : Unit => 1) 1 := by
    simpa only [zero_add] using weightedSupportLE_mul
      (weightedSupportLE_C (fun _ : Unit => 1) 0 (p:ℚ)) (weightedSupportLE_X _ i)
  let A : Nil G := {T with orbit := F.polynomialOrbitSubstitute a ha T.orbit}
  refine ⟨A,ht,rfl,fun n => ?_⟩
  refine congrArg (fun z : F.Group => T.observable (QuotientGroup.mk z))
    (F.polynomialOrbitSubstitute_eval a ha T.orbit (fun _ => (n:ℤ)) (fun _ => (p*n:ℕ)) ?_)
  intro i
  simp [a]

theorem mem_divided_iff (hp : 0 < p) :
    n ∈ Ico (l ⌈/⌉ p) (r ⌈/⌉ p) ↔ p*n ∈ Ico l r := by
  rw [mem_Ico,mem_Ico,ceilDiv_le_iff_le_mul hp,
    ← not_le (a:=r ⌈/⌉ p),ceilDiv_le_iff_le_mul hp,not_le]

theorem divided_test (hp : 0 < p) (hu : u ∈ starts x) (hf : NativeTest G h q u f) :
    NativeTest G (dividedLength h p) q (dividedStart x p u) (fun n => f (p*n)) := by
  obtain ⟨T,hT,hn,l,r,b,hl,hlr,hr,hb,hb',ψ,hψ,hψ',he⟩ := hf
  obtain ⟨A,hA,hB,hE⟩ := rescale_niltest T p hT
  obtain ⟨h₁,h₂⟩ := divided_cut hp hu hl hr
  refine ⟨A,hA,hB.trans_le hn, l ⌈/⌉ p, r ⌈/⌉ p,b,h₁,
    (gc_mul_ceilDiv hp).monotone_l hlr,h₂,hb,hb',fun n => ψ (p*n),?_,fun _ => hψ' _,?_⟩
  · simpa only [zero_add] using Abelian.periodic_affine hψ 0 p
  intro n
  simp only [he,hE,mem_divided_iff hp]

theorem divided_varies (hp : 0 < p) (hu : u ∈ starts x) (hf : Varies s m h q u f) :
    Varies s m (dividedLength h p) q (dividedStart x p u) (fun n => f (p*n)) := by
  obtain ⟨d,hd,G,hG⟩ := hf
  exact ⟨d,hd,G,divided_test hp hu hG⟩

end LastBlock

end
end AffineElliott
end
