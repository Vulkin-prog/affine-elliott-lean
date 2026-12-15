module

public import Chowla.Terminal.Proof
public import Chowla.Direct.Main
public import Chowla.Minimax.Complete
public import Chowla.Raising.Source
public import Chowla.Ladder.ThetaGRH

/-! # The uniform dyadic conclusion for actual inverse witnesses

The complexity and detection threshold are fixed before the tolerance
in the local cancellation statement. In particular they are independent
of the stage of the array.
-/

@[expose] public noncomputable section
open Filter
namespace Chowla.Ladder
open Direct Wave

/-- Uniformity for one source of interval tests. -/
def LocalDecay (A : Source) : Prop :=
  ∀ b : ℝ, 0 < b → ∃ D : ℕ, ∀ᶠ d in arrays, ∀ x h : ℕ, d.x = (x:ℝ) →
    D ≤ h → h ≤ x → @mean d.sig A.system x h ≤ b

/-- Inverse witnesses and all of the approximation data for one fixed
detection threshold, uniform in the sample length. -/
theorem native_source (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (s : ℕ) (hs : 1 ≤ s) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (A : Source) (κ : ℝ), 0 < κ ∧
      (∀ M : ℕ, 0 < M → Sieve.InverseOn (s+1) M δ κ (fun u => u ∈ A.tests)) ∧
      SourceBounds s A ∧ SmallApprox A.system ∧ LocalDecay A := by
  obtain ⟨A,κ,hκ,hi,hA,q,hq,hN⟩ := exists_source s hs δ hδ
  have hI : Minimax.InverseFamily NativeWord :=
    ⟨fun _ _ _ h => h.bound, exists_native_inverse⟩
  obtain ⟨ha,t,ht,h⟩ := Minimax.estimates_of_native_source hs hA hN hI
    (Minimax.all_comparisons s q hq)
  have hm := Terminal.terminal_estimate hGRH s q A hs hq hN
  refine ⟨A,κ,hκ,hi,hA,ha,fun b hb => ?_⟩
  let c := min t (1/2)
  have hc : 0 < c := lt_min ht (by norm_num)
  have hc' : c < 1 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
  exact local_of_marked (theta_of_grh hGRH) hA.waveNets (h c hc (min_le_left ..))
    hm hc hc' (fun _ h _ hz => A.system.rotate _ hz h) hb

end Chowla.Ladder
