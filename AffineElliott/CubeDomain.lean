module

public import AffineElliott.ConvexTest

/-! # The convex body of all base points and steps of a lattice cube -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open MeasureTheory OAI.Erdos3
variable {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {M s : ℕ} {u : ι → ℤ}
    {X : ℕ → ℝ} {w : ℕ → (ι → ZMod M) → ℂ} {x : ℝ}

abbrev Vertex (s : ℕ) := Fin s → Bool
abbrev Axes (s : ℕ) (ι : Type) := CubeCoord s × ι

def origin (s : ℕ) : Vertex s := fun _ => false

def vertex {G : Type} [AddCommGroup G] (ω : Vertex s) (p : Axes s ι → G) :=
  fun j => corner (fun i => p (i,j)) ω

def start {G : Type} (p : Axes s ι → G) := fun j => p (none,j)

def diagonal {G : Type} [Zero G] (s : ℕ) (p : ι → G) :=
  fun i : Axes s ι => baseCoord s (p i.2) i.1

omit [Fintype ι] in
@[simp] theorem vertex_origin {G : Type} [AddCommGroup G] (p : Axes s ι → G) :
    vertex (origin s) p = start p := by
  ext j
  simp [vertex,origin,corner,start,cubeShift]

omit [Fintype ι] in
@[simp] theorem vertex_diagonal {G : Type} [AddCommGroup G] (p : ι → G) (ω : Vertex s) :
    vertex ω (diagonal s p) = p := funext fun j => corner_base (p j) ω

omit [Fintype ι] in
theorem vertex_axis {G : Type} [AddCommGroup G] (p : Axes s ι → G) (i : Fin s) (j : ι) :
    vertex (cubeAxis i) p j = p (none,j) + p (some i,j) := by simp [vertex,corner]

omit [Fintype ι] in
theorem vertex_mod (q : ℕ) (p : Axes s ι → ℤ) (ω : Vertex s) :
    vertex ω (reduce q p) = reduce q (vertex ω p) := by
  ext j
  simp [vertex,corner,cubeShift,reduce]

omit [Fintype ι] in
theorem vertex_scaled (x : ℝ) (p : Axes s ι → ℤ) (ω : Vertex s) :
    vertex ω (scaled x p) = scaled x (vertex ω p) := by
  ext j
  simp [vertex,corner,cubeShift,scaled,add_div,sum_div,ite_div]

omit [Fintype ι] in
def vertexMap (ι : Type) (ω : Vertex s) : (Axes s ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun := vertex ω
  map_add' p q := by
    funext j
    obtain ⟨l,hl⟩ := corner_linear ω
    exact (hl _).symm.trans ((l.map_add (fun i => p (i,j)) (fun i => q (i,j))).trans
      (congrArg₂ (·+·) (hl _) (hl _)))
  map_smul' c p := by
    funext j
    obtain ⟨l,hl⟩ := corner_linear ω
    exact (hl _).symm.trans ((l.map_smul c (fun i => p (i,j))).trans
      (congrArg (c • ·) (hl _)))

def cubes (K : Set (ι → ℝ)) (s : ℕ) :=
  ⋂ ω : Vertex s, (vertexMap ι ω) ⁻¹' K

omit [Fintype ι] in
theorem mem_cubes {p : Axes s ι → ℝ} : p ∈ cubes K s ↔ ∀ ω, vertex ω p ∈ K :=
  Set.mem_iInter

theorem Body.cubes (h : Body K) (s : ℕ) : Body (Directions.cubes K s) := by
  have hc (ω : Vertex s) := (vertexMap ι ω).continuous_of_finiteDimensional
  constructor
  · have hcl : IsClosed (Directions.cubes K s) :=
      isClosed_iInter fun ω => h.compact.isClosed.preimage (hc ω)
    obtain ⟨B,hB,hb⟩ := h.bound
    apply (isCompact_closedBall (0 : Axes s ι → ℝ) (B+B)).of_isClosed_subset hcl
    intro p hp
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (add_nonneg hB hB)]
    have hh (ω : Vertex s) (j : ι) : ‖vertex ω p j‖ ≤ B :=
      (norm_le_pi_norm _ _).trans (hb _ (mem_cubes.mp hp ω))
    rintro ⟨_|i,j⟩
    · exact (show ‖p (none,j)‖ ≤ B by simpa [start] using hh (origin s) j).trans
        (le_add_of_nonneg_right hB)
    have hs := (norm_sub_le _ _).trans (add_le_add (hh (cubeAxis i) j) (hh (origin s) j))
    simpa only [vertex_axis,vertex_origin,start,add_sub_cancel_left] using hs
  · exact convex_iInter fun ω => h.convex.linear_preimage (vertexMap ι ω)
  obtain ⟨z,hz⟩ := h.inside
  have ho : IsOpen (Directions.cubes (interior K) s) :=
    isOpen_iInter_of_finite fun ω => isOpen_interior.preimage (hc ω)
  have hs : Directions.cubes (interior K) s ⊆ Directions.cubes K s :=
    fun _ hp => mem_cubes.mpr fun ω => interior_subset (mem_cubes.mp hp ω)
  exact ⟨diagonal s z,interior_maximal hs ho (mem_cubes.mpr fun ω => by simpa using hz)⟩

def cubeWeight (s : ℕ) (w : (ι → ZMod M) → ℂ) (r : Axes s ι → ZMod M) :=
  cubeTensor (fun ω => w (vertex ω r))

theorem Body.cube_test (h : Body K) (hw : ∀ᶠ i in atTop, ∀ r, ‖w i r‖ ≤ 1)
    (s : ℕ) (X : ℕ → ℝ) :
    Test X (fun i => mask (Directions.cubes K s) (X i) (cubeWeight s (w i)))
      (fun i => window (Directions.cubes K s) (cubeWeight s (w i))) :=
  (h.cubes s).test (hw.mono fun _ hi _ => tensor_disk (fun _ => hi _)) X

omit [Fintype ι] in
theorem mask_cubes (K : Set (ι → ℝ)) (w : (ι → ZMod M) → ℂ)
    (x : ℝ) (p : Axes s ι → ℤ) :
    mask (cubes K s) x (cubeWeight s w) p = cubeTensor (fun ω => mask K x w (vertex ω p)) := by
  rw [mask]
  split
  next h =>
    have hm (ω : Vertex s) : scaled x (vertex ω p) ∈ K :=
      vertex_scaled x p ω ▸ mem_cubes.mp h ω
    simp only [cubeWeight,mask,hm,ite_true,vertex_mod]
  next h =>
    rw [mem_cubes] at h
    push Not at h
    obtain ⟨ω,hω⟩ := h
    symm
    by_contra hn
    have hh := mask_mem (tensor_nz hn ω)
    rw [← vertex_scaled] at hh
    exact hω hh

end Directions

end
end AffineElliott
end
