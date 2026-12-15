module

public import AffineElliott.MixedVertices

/-! # Vanishing of all cube moments in the absence of box detection -/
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

def outer (s : ℕ) (Ψ : (ι → ℝ) → ℂ) (z : Axes s ι → ℝ) :=
  ∏ ω : Vertex s, if ω = origin s then 1 else
    conjugationPower (booleanWeight ω) (Ψ (vertex ω z))

theorem Waves.outer_waves {Ψ : ℕ → (ι → ℝ) → ℂ} (h : Waves K Ψ) (s : ℕ) :
    Waves (cubes K s) (fun i => outer s (Ψ i)) := by
  unfold outer
  apply Waves.prod (F:=fun ω i z => if ω = origin s then 1 else
    conjugationPower (booleanWeight ω) (Ψ i (vertex ω z)))
  intro ω _
  by_cases he : ω = origin s
  · simp only [he,ite_true]
    exact Waves.constants (Eventually.of_forall fun _ => norm_one.le)
  simp only [ite_eq_right he]
  exact (h.compose (vertexMap ι ω).continuous_of_finiteDimensional
    (fun _ hz => mem_cubes.mp hz ω)).conjugate _

theorem outer_identity {Ψ : (ι → ℝ) → ℂ} {F D H : G → ℕ → ℂ} {x : ℝ}
    (he : ∀ p : ι → ℤ, scaled x p ∈ K → lines u D p = Ψ (scaled x p) * lines u H p)
    {n : Axes s ι → ℤ} (hn : scaled x n ∈ cubes K s) :
    lines (faces s u) (mix s F D) n =
      outer s Ψ (scaled x n) * lines (faces s u) (mix s F H) n := by
  rw [mix_lines,mix_lines,outer,← prod_mul_distrib]
  refine prod_congr rfl fun ω _ => ?_
  have hv := mem_cubes.mp hn ω
  rw [vertex_scaled] at hv
  by_cases h : ω = origin s
  · simp [h]
  simp only [ite_eq_right h,vertex_scaled,he _ hv,map_mul]

theorem mixed_zero (h : Geometry K u) (hX : Tendsto X atTop atTop) (hM : 0 < M)
    (hw : BoundedWeight w) (hf : OnDisk f) (hb : BoxSmall K X (fun i => row u (f i) (w i)))
    {D : ℕ → G → ℕ → ℂ} {Ψ : ℕ → (ι → ℝ) → ℂ}
    (ha : ∀ j, Approx X X (fun i => g i j)) (ht : Waves K Ψ)
    (he : ∀ᶠ i in atTop, ∀ p, scaled (X i) p ∈ K →
      lines u (D i) p = Ψ i (scaled (X i) p) * lines u (g i) p) (s : ℕ) :
    Tendsto (avg X (fun i => mask (cubes K s) (X i) (cubeWeight s (w i)))
      (fun i => lines (faces s u) (mix s (f i) (D i)))) atTop (𝓝 0) := by
  have hh := mixed_silent h hX hM hw hf hb ha s one_pos
    ((ht.outer_waves s).test (h.body.cubes s) (w:=fun _ _ => (1:ℂ))
      (M:=1) (Eventually.of_forall fun _ _ => norm_one.le) X) (weigh_supported ..)
  apply hh.congr'
  filter_upwards [he] with i hi
  apply latticeMean_congr
  intro n
  dsimp only [markedTest]
  by_cases hn : scaled (X i) n ∈ cubes K s
  · rw [outer_identity hi hn]
    simp only [weigh,mask,hn,ite_true]
    ring
  simp [weigh,mask,hn]

theorem box_uniformity (h : Geometry K u) (hX : Tendsto X atTop atTop) (hM : 0 < M)
    (hw : BoundedWeight w) (hf : OnDisk f) (hb : BoxSmall K X (fun i => row u (f i) (w i)))
    {D : ℕ → G → ℕ → ℂ} {Ψ : ℕ → (ι → ℝ) → ℂ}
    (hd : OnDisk D) (hq : ∀ j, Quiet X (fun i n => f i j n - D i j n))
    (ha : ∀ j, Approx X X (fun i => g i j)) (ht : Waves K Ψ)
    (he : ∀ᶠ i in atTop, ∀ p, scaled (X i) p ∈ K →
      lines u (D i) p = Ψ i (scaled (X i) p) * lines u (g i) p) (s : ℕ) :
    RegionSmall K X s (fun i => row u (f i) (w i)) := by
  apply h.body.norm_limit hX
  have h₁ := mix_change h hX hM hw hf hd hq (s+1)
  have h₂ := mixed_zero h hX hM hw hf hb ha ht he (s+1)
  simpa only [zero_add,sub_add_cancel] using h₁.add h₂

end Directions

end
end AffineElliott
end
