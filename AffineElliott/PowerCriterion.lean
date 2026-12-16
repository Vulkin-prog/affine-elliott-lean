module

public import AffineElliott.GraphInduction

/-! # Sufficient local inputs for the terminal power estimate on arrays -/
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
variable {D : Scene} {a b B C α β γ p q : ℝ} {s d j m : ℕ} {F : Filter Scene}

variable {X Z : ℕ → ℝ} {σ : ℕ → Signal} {E : ℝ}

/-- Push the outer sequence to the filter of all eligible inner parameters.
This permits a different eventual threshold for each fixed polynomial step. -/
def parameterScenes (X Z : ℕ → ℝ) (σ : ℕ → Signal) (a b B C : ℝ) (j : ℕ) : Filter Scene :=
  Filter.bind atTop fun i : ℕ => Filter.principal
    {D | ∃ P Q h S, Parameters (X i) (Z i) P Q h S a b B C ∧ D = ⟨σ i,Z i,P,Q,h,S,j⟩}

theorem parameter_iff {p : Scene → Prop} :
    (∀ᶠ D in parameterScenes X Z σ a b B C j, p D) ↔
      ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
        p ⟨σ i,Z i,P,Q,h,S,j⟩ := by
  unfold parameterScenes
  rw [eventually_bind]
  simp only [eventually_principal,Set.mem_ofPred_eq]
  constructor
  · exact fun h => h.mono fun _ hi P Q l S w => hi _ ⟨P,Q,l,S,w,rfl⟩
  intro h
  filter_upwards [h] with i hi
  rintro D ⟨P,Q,l,S,w,rfl⟩
  exact hi P Q l S w

theorem parameter_scenes_le (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (C : ℝ) (j : ℕ) :
    parameterScenes X Z σ a b B C j ≤ scenes (a/2) b (2*B) C j := by
  intro M hM
  change ∀ᶠ D in parameterScenes X Z σ a b B C j, D ∈ M
  apply parameter_iff.mpr
  have hm : ∀ᶠ D in scenes (a/2) b (2*B) C j, D ∈ M := hM
  filter_upwards [to_window hs.1 hn ha hb hB C,(tendsto_arrays
    (hn.control hs)).eventually (along_iff.mp hm)] with i hw hi
  exact fun P Q h S w => hi P Q h S (hw P Q h S w)

/-- The two hypotheses refer to one correlated pair and to the graph of
linear identifications respectively. The conclusion allows varying geometry,
an arbitrary number of marks fixed in advance, and all eligible subwindows. -/
theorem terminal_power_of_inputs (hGRH : DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s m : ℕ) (h : GraphInputs (scenes (a/2) b (2*B) C j)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
      maximal ⟨σ i,Z i,P,Q,h,S,j⟩ s m (log ((P:ℝ)^η)) ≤ 1/(P:ℝ)^η := by
  obtain ⟨β,hβ,hsh⟩ := archimedean_power hGRH hs
  have hf := parameter_scenes_le hs hn ha hb hB C j
  have hsh' (s : ℕ) : ∀ᶠ D in parameterScenes X Z σ a b B C j,
      Sharp D (2*((s+1+2:ℕ):ℝ)) ((D.P:ℝ)^β) :=
    parameter_iff.mpr (hsh hn ha hb hB hC (by positivity) j)
  have hb' : b ≤ 2*B := by linarith
  obtain ⟨γ,hγ,he⟩ := graph_induction hGRH (half_pos ha) hb hb' hC hf hβ hsh' h m s
  obtain ⟨η,hη,hu⟩ := power_of_common (half_pos ha) hb hb' hC hf hγ he
  exact ⟨η,hη,parameter_iff.mp hu⟩

end LastBlock

end
end AffineElliott
end
