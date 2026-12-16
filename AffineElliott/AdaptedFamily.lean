module

public import AffineElliott.AdaptedMetric
public import AffineElliott.PowerDrop
public import AffineElliott.OneGeometry
public import AffineElliott.PowerTorus

/-! # Using a single adapted geometry for the family -/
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

def adaptedLoss (d : ℕ) : ℝ := 1 + (adaptedDegree d:ℝ)

theorem adaptedLoss_one (d : ℕ) : 1 ≤ adaptedLoss d :=
  le_add_of_nonneg_right (Nat.cast_nonneg _)

def OrderedLayers (G : Geometry s d) : Prop :=
  ∃ w : Fin d → ℕ, Monotone w ∧ IsCentralLieBasis G.model.basis ∧
    ∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})

theorem adapted_family (hy : 0 < D.Y) (h : D.Many (exp p) (NativeTest G D.h p))
    (hp : 1 ≤ p) (hq : adaptedLoss d * p ≤ q) :
    ∃ G' : Geometry s d, OrderedLayers G' ∧ D.Many (exp q) (NativeTest G' D.h q) := by
  obtain ⟨A⟩ := basis_grid hp (Adapted.geometry_of_many hy h)
  let E : Geometry s d := { L := G.L, model := A.model }
  refine ⟨E,⟨A.A.weight,A.A.sorted,A.A.central,A.A.layers⟩,many_mono (G:=E) ?_ hq⟩
  have hle := le_mul_of_one_le_left (zero_le_one.trans hp) (adaptedLoss_one d)
  apply (h.mono (exp_le_exp.mpr hle)).map
  rintro u f _ ⟨t,ht⟩
  obtain ⟨l,r,m,hl,hr,hu,hm,hb,hw⟩ := ht.data
  exact ⟨A.rebase t,A.rebase_complexity ht.complexity,ht.norm,l,r,m,hl,hr,hu,hm,
    hb.trans (exp_le_exp.mpr hle),hw⟩

end LastBlock

end
end AffineElliott
end
