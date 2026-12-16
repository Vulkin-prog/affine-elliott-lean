module

public import AffineElliott.CentralGraph

/-! # A sufficient criterion for the full terminal power bound -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Terminal
open Chowla.Ladder (R)
open Chowla.Direct (Geometry)
open Module ErdosGRH
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff
variable {D : Scene} {a b B C α β γ p q : ℝ} {s d j m : ℕ}

/-- The remaining input can be restricted to the graph on nonzero
central characters. There is no nilsequence discrepancy hypothesis. -/
theorem power_of_central_graph (hGRH : DirichletLNonvanishingRightOfHalf)
    {F : Filter Scene} (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (hf : F ≤ scenes a b B C j) (hβ : 0 < β) (hα : 0 < α) (hα' : 16*α ≤ 1)
    (hsharp : ∀ᶠ D in F, Sharp D (2*((s+1+2:ℕ):ℝ)) ((D.P:ℝ)^β))
    (hne : ∀ᶠ D in F, ¬ CentralGraph D s m (α * R D.x)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ D in F,
      maximal D s m (log ((D.P:ℝ)^η)) ≤ 1/(D.P:ℝ)^η := by
  obtain ⟨γ,hγ,hg⟩ := require_graph hGRH ha hb hB hC j s m hβ hα hα'
  apply power_of_common ha hb hB hC hf hγ
  filter_upwards [hg.filter_mono hf,hsharp,hne] with D he hs hn
  exact fun h => hn (he hs h)

/-- Apply the criterion under the arithmetic hypotheses on the array.
The exponent β of the common twist is supplied by the Mellin estimate. -/
theorem terminal_of_graphs (hGRH : DirichletLNonvanishingRightOfHalf)
    {X Z : ℕ → ℝ} {σ : ℕ → Signal} {E : ℝ}
    (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s m : ℕ) (hα : 0 < α) (hα' : 16*α ≤ 1)
    (hne : ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
      ¬ CentralGraph ⟨σ i,Z i,P,Q,h,S,j⟩ s m (α*R (Z i))) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
      maximal ⟨σ i,Z i,P,Q,h,S,j⟩ s m (log ((P:ℝ)^η)) ≤ 1/(P:ℝ)^η := by
  obtain ⟨β,hβ,h⟩ := archimedean_power hGRH hs
  let F := scenes (a/2) b (2*B) C j ⊓
    Filter.principal {D : Scene | Sharp D (2*((s+1+2:ℕ):ℝ)) ((D.P:ℝ)^β) ∧
      ¬ CentralGraph D s m (α*R D.x)}
  have hg : ∀ᶠ D in F, Sharp D (2*((s+1+2:ℕ):ℝ)) ((D.P:ℝ)^β) ∧
      ¬ CentralGraph D s m (α*R D.x) := (eventually_principal.mpr (fun _ h => h)).filter_mono
        inf_le_right
  obtain ⟨η,hη,he⟩ := power_of_central_graph hGRH (half_pos ha) hb
    (by linarith : b ≤ 2*B) hC (show F ≤ scenes (a/2) b (2*B) C j from inf_le_left)
    hβ hα hα' (hg.mono fun _ h => h.1) (hg.mono fun _ h => h.2)
  refine ⟨η,hη,?_⟩
  filter_upwards [h hn ha hb hB hC (by positivity : 0 ≤ 2*((s+1+2:ℕ):ℝ)) j,hne,
    to_window hs.1 hn ha hb hB C,(tendsto_arrays (hn.control hs)).eventually
      (along_iff.mp (eventually_inf_principal.mp he))] with i hi he' hw hp
  intro P Q H S w
  exact hp P Q H S (hw P Q H S w) ⟨hi P Q H S w,he' P Q H S w⟩

end LastBlock

end
end AffineElliott
end
