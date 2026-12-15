module

public import AffineElliott.BaseWeight
public import AffineElliott.MultiFormula

/-! # Keeping the initial vertex intact in a multilinear cube -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open OAI.Erdos3
variable {ι G : Type} [Fintype ι] [Fintype G] {K : Set (ι → ℝ)} {u : G → ι → ℤ}
    {M s : ℕ} {X : ℕ → ℝ} {w : ℕ → (ι → ZMod M) → ℂ}
    {f g : ℕ → G → ℕ → ℂ}

def away (s : ℕ) (G : Type) [Fintype G] :=
  univ.filter (fun r : Vertex s × G => r.1 ≠ origin s)

def mix (s : ℕ) (f g : G → ℕ → ℂ) (r : Vertex s × G) :=
  if r.1 = origin s then f r.2 else atFaces s g r

omit [Fintype G] in
theorem mixed_disk (hf : OnDisk f) (hg : OnDisk g) (s : ℕ) :
    OnDisk (fun i => mix s (f i) (g i)) := by
  filter_upwards [hf,faces_disk hg s] with i hi hi' r n
  unfold mix
  split
  · exact hi _ _
  exact hi' r n

theorem omit_mixed (s : ℕ) (u : G → ι → ℤ) (f g : ℕ → G → ℕ → ℂ) :
    omitLines (away s G) (faces s u) (fun i => mix s (f i) (g i)) =
      (fun i n => lines u (f i) (start n)) := by
  funext i n
  rw [omitLines,lines,Fintype.prod_prod_type,prod_eq_single_of_mem (origin s) (mem_univ _)]
  · simp [mix,away,faces,face_dot,lines]
  intro ω _ hω
  simp [away,hω]

theorem mixed_silent (h : Geometry K u) (hX : Tendsto X atTop atTop) (hM : 0 < M)
    (hw : BoundedWeight w) (hf : OnDisk f)
    (hb : BoxSmall K X (fun i => row u (f i) (w i)))
    (ha : ∀ j, Approx X X (fun i => g i j)) (s : ℕ) :
    Silent (cubes K s) X (fun i => cubeWeight s (w i))
      (fun i => lines (faces s u) (mix s (f i) (g i))) := by
  have hg : OnDisk g := eventually_all.mpr fun j => (ha j).1
  apply silent_complete (S:=away s G) (h.body.cubes s) hX hM (cube_bound hw s)
    (h.independent.faces (fun j => (h.positive j).nonzero h.body) s)
    (fun r => (h.positive r.2).face r.1) (mixed_disk hf hg s)
  · intro r hr
    simp only [mix,ite_eq_right (mem_filter.mp hr).2]
    exact (ha r.2).conjugate _
  rw [omit_mixed]
  exact base_silent h.body hX hM hw hf hb s

theorem mix_lines (s : ℕ) (u : G → ι → ℤ) (f g : G → ℕ → ℂ) (n : Axes s ι → ℤ) :
    lines (faces s u) (mix s f g) n = ∏ ω : Vertex s,
      if ω = origin s then lines u f (start n)
      else conjugationPower (booleanWeight ω) (lines u g (vertex ω n)) := by
  rw [lines,Fintype.prod_prod_type]
  refine prod_congr rfl fun ω _ => ?_
  by_cases he : ω = origin s
  · simp [mix,he,lines,faces,face_dot]
  simp [mix,he,atFaces,lines,faces,face_dot,map_prod]

theorem mix_change (h : Geometry K u) (hX : Tendsto X atTop atTop) (hM : 0 < M)
    (hw : BoundedWeight w) (hf : OnDisk f) (hg : OnDisk g)
    (hq : ∀ j, Quiet X (fun i n => f i j n - g i j n)) (s : ℕ) :
    Tendsto (fun i => cubeMoment K s (X i) (row u (f i) (w i)) -
      avg X (fun l => mask (cubes K s) (X l) (cubeWeight s (w l)))
        (fun l => lines (faces s u) (mix s (f l) (g l))) i) atTop (𝓝 0) := by
  have hh := avg_change (h.body.cubes s) hX hM (h.body.cube_test hw s X)
    (Eventually.of_forall fun _ _ hn => mask_mem hn)
    (h.independent.faces (fun j => (h.positive j).nonzero h.body) s)
    (fun r => (h.positive r.2).face r.1) (faces_disk hf s) (mixed_disk hf hg s)
  have h₁ (r : Vertex s × G) :
      Quiet X (fun i n => atFaces s (f i) r n - mix s (f i) (g i) r n) := by
    obtain ⟨ω,j⟩ := r
    by_cases he : ω = origin s
    · subst ω
      simp [mix,atFaces,origin,booleanWeight,conjugationPower,Quiet.zero]
    simpa only [mix,ite_eq_right he,atFaces,map_sub] using
      (hq j).conjugate (booleanWeight ω)
  simp only [row_moment]
  exact hh h₁

end Directions

end
end AffineElliott
end
