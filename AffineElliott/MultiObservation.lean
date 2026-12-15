module

public import AffineElliott.ClassObservation
public import AffineElliott.ClassInverse

/-! # The joint rough-part and Liouville assertion of Theorem 9.1 -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
variable {ι G : Type} [Fintype ι] [Fintype G] {K : Set (ι → ℝ)} {u : G → ι → ℤ}
    {L : G → Parallel} {M d : ℕ} {α B δ x : ℝ} {X : ℕ → ℝ}
    {S : ℕ → SiteData L} {E : ℕ → FitData L} {w : ℕ → (ι → ZMod M) → ℂ}

abbrev ObsData (L : G → Parallel) := (j : G) → Fin ((L j).k+1) → Observation
abbrev CutData (L : G → Parallel) := (j : G) → Fin ((L j).k+1) → ℝ

def observations (L : G → Parallel) (u : G → ι → ℤ) (A : ObsData L) (y : CutData L)
    (w : (ι → ZMod M) → ℂ) :=
  row u (fun j => obs (L j).a (L j).b (A j) (y j)) w

def expectations (L : G → Parallel) (A : ObsData L) (x : ℝ) (y : CutData L) :=
  ∏ j, expected (A j) x (y j)

theorem multi_observation (hG : Input L) (h : Geometry K u) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (hX : Tendsto X atTop atTop)
    {y : ℕ → CutData L} (hy : ∀ j, Cutoffs X (fun i => y i j) α) (hw : BoundedWeight w)
    (A : ℕ → ObsData L) (d : ℕ) :
    RegionSmall K X d (fun i n => observations L u (A i) (y i) (w i) n -
      w i (reduce M n) * expectations L (A i) (X i) (y i)) := by
  let f := fun i j => obs (L j).a (L j).b (A i j) (y i j)
  let g := fun i j (_ : ℕ) => expected (A i j) (X i) (y i j)
  have hf : OnDisk f := by
    refine Eventually.of_forall fun i j n => ?_
    unfold f obs
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => Observation.disk ..)
  have hg : OnDisk g := by
    refine Eventually.of_forall fun i j n => ?_
    unfold g expected
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => Observation.mean_bound ..)
  exact product_change h.body hX hM hw h.independent h.positive hf hg
    (fun j => quiet_observation (hG j) (L j).forms hα hu hX (hy j) (fun i => A i j)) d

end Directions

end
end AffineElliott
end
