module

public import AffineElliott.PowerCenter
public import AffineElliott.PolynomialQuotient
public import AffineElliott.QuotientTest

/-! # Removing an invariant rational line at polynomial cost -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Direct Chowla.Terminal Chowla.Vertical Chowla.LocalLift
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open scoped TensorProduct BigOperators NNReal
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff
variable {s d r : ℕ} {G : Geometry s d} {D : Scene} {p q : ℝ}

def verticalLoss (s d : ℕ) : ℝ := descentLoss s d * (quotientDegree d:ℝ)

theorem verticalLoss_one (s d : ℕ) : 1 ≤ verticalLoss s d :=
  one_le_mul_of_one_le_of_one_le (descentLoss_one s d) (quotientDegree_one d)

/-- The line chosen from the frequency works for the entire family of blocks.
The same quotient preserves every value at logarithmic cost linear in p. -/
theorem central_drop (v : G.L) (hv : v ≠ 0) (hz : ∀ w : G.L, ⁅v,w⁆ = 0)
    (hp : 1 ≤ p) (hG : G.model.GeometryComplexityLE p)
    (hb : ∀ i, rationalLogHeight (G.model.basis.repr v i) ≤ p)
    (hcost : verticalLoss s d * p ≤ q) :
    ∃ n < d, ∃ E : Geometry s n,
      ∀ D : Scene, D.Many (exp p) (fun u f => ∃ t : Nil G, Native G D.h p u f t ∧ Invariant G v t) →
      D.Many (exp q) (NativeTest E D.h q) := by
  classical
  let I := centralIdeal v hz
  have hspan : Submodule.span ℚ (Set.range (fun _ : Unit => v)) = I.toSubmodule := by
    simp [I,centralIdeal]
  obtain ⟨n,hn,B,hF,hΓ,hB,he⟩ := fixed_quotient G.model (fun _ : Unit => v) I
    (by simp) hspan hp hG (fun _ => hb)
  let : FiniteDimensional ℚ (G.L ⧸ I) := B.basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (G.L ⧸ I))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (G.L ⧸ I)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (G.L ⧸ I)) := realification_moduleTopology_t2 B.basis
  let E : Geometry s n := { L := G.L ⧸ I, model := B }
  have hp' := zero_le_one.trans hp
  have h₁ := le_mul_of_one_le_left hp' (quotientDegree_one d)
  have hpq' := (le_mul_of_one_le_left (hp'.trans h₁) (descentLoss_one s d)).trans
    (by simpa only [verticalLoss,mul_assoc] using hcost : descentLoss s d *
      ((quotientDegree d:ℝ)*p) ≤ q)
  have hpq := h₁.trans hpq'
  refine ⟨n,FH.center_quotient_lt (G:=G) v hv hz B,E,?_⟩
  intro D h
  apply (h.mono (exp_le_exp.mpr hpq)).map
  rintro u f _ ⟨t,ht,hi⟩
  have hI : G.model.filtration.layer (s+1) ≤ I.toSubmodule :=
    by rw [G.model.filtration.terminal]; exact bot_le
  obtain ⟨U,_,hu,hU,_,heval,_⟩ := descend_invariant s G.model I hI B hF hΓ t
    ((quotientDegree d:ℝ)*p) hn (hp.trans h₁) (ht.complexity.mono h₁) hB (fun i j => he j i) hi
  obtain ⟨l,r,m,hl,hr,hu',hm,hmb,ψ,hψ,hψ',hf⟩ := ht.data
  refine ⟨U,hU.mono (by simpa only [verticalLoss,mul_assoc] using hcost),hu.le.trans ht.norm,l,r,m,hl,hr,hu',hm,
    hmb.trans (exp_le_exp.mpr hpq),ψ,hψ,hψ',fun n => ?_⟩
  change f n = if n ∈ Ico l r then ψ n * U.eval (fun _ => n) else 0
  rw [heval,hf]

end LastBlock

end
end AffineElliott
end
