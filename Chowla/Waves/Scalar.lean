module

public import Chowla.Prefix.Ordinary
public import Chowla.Waves.Detection
public import Chowla.Waves.Auxiliary
public import Chowla.Ladder.Native

/-! # Recovery with an actual source of inverse tests, one cutoff at a time -/
@[expose] public noncomputable section
open Filter Finset
namespace Chowla.Wave
open Law Ladder

/-- The only information required about the values of the observation,
in addition to its pointwise bound and fixed-dilation identities. -/
def Transfer (u : Cut) : Prop :=
  ∀ A : Source, LocalDecay A → Local u A.system

/-- Distinct-site moments of any real triangular array with the transferred
local cancellation estimates. The cutoff law has mass one on the unit prefix. -/
theorem scalar (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (u : Cut) (ht : Transfer u) (s : Finset ℕ) (hs : s.Nonempty) :
    correlation u s = 0 := by
  refine shifted u (Prefix.ordinary_recovery u) ?_ s hs
  intro j hj δ hδ
  obtain _|k := j
  · omega
  obtain ⟨A,κ,hκ,hi,hA,ha,hh⟩ := native_source hGRH k (by omega) δ hδ
  exact ⟨κ,A,hκ,(eventually_gt_atTop 0).mono hi,
    marked_of_plain (plain_of_local (ht A hh)) (change (theta_of_grh hGRH) hA.gram ha)⟩

end Chowla.Wave
