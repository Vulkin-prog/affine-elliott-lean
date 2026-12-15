module

public import AffineElliott.CubeDomain

/-! # Distinct class directions remain independent at all cube vertices -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open MeasureTheory OAI.Erdos3
variable {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {M s : ℕ} {u : ι → ℤ}
    {X : ℕ → ℝ} {w : ℕ → (ι → ZMod M) → ℂ} {x : ℝ}
variable {ω ν : Vertex s} {v : ι → ℤ} {G : Type} [Fintype G] {a : G → ι → ℤ}

def face (ω : Vertex s) (u : ι → ℤ) (i : Axes s ι) : ℤ :=
  match i.1 with
  | none => u i.2
  | some j => if ω j then u i.2 else 0

theorem face_dot (u : ι → ℤ) (ω : Vertex s) (p : Axes s ι → ℤ) :
    face ω u ⬝ᵥ p = u ⬝ᵥ vertex ω p := by
  unfold dotProduct
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_option]
  simp only [face,vertex,corner,cubeShift,mul_add,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by split <;> simp

theorem face_form (u : ι → ℤ) (ω : Vertex s) (p : Axes s ι → ℝ) :
    form (face ω u) p = form u (vertex ω p) := by
  unfold form dotProduct
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_option]
  simp only [face,vertex,corner,cubeShift,mul_add,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by split <;> simp

theorem Positive.face (h : Positive K u) (ω : Vertex s) :
    Positive (cubes K s) (Directions.face ω u) := by
  intro z hz
  rw [face_form]
  exact h _ (mem_cubes.mp hz ω)

theorem Separates.face (h : Separates u v) (ω ν : Vertex s) :
    Separates (Directions.face ω u) (Directions.face ν v) := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨diagonal s p,by simpa only [face_dot,vertex_diagonal] using hp,
    by simpa only [face_dot,vertex_diagonal] using he⟩

def spoke (i : Fin s) (a b : ι → ℤ) (l : Axes s ι) : ℤ :=
  match l.1 with
  | none => a l.2
  | some j => if j = i then b l.2 else 0

omit [Fintype ι] in
theorem vertex_spoke (ω : Vertex s) (i : Fin s) (a b : ι → ℤ) :
    vertex ω (spoke i a b) = a + if ω i then b else 0 := by
  funext j
  rw [vertex,corner,cubeShift,sum_eq_single i]
  · cases hi : ω i <;> simp [spoke]
  · intro k _ hki
    simp [spoke,hki]
  simp

theorem different_vertex (hu : u ≠ 0) (hne : ω ≠ ν) (v : ι → ℤ) :
    Separates (face ω u) (face ν v) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  obtain ⟨j,hj⟩ := coordinate hu
  let b : ι → ℤ := Pi.single j 1
  have he : u ⬝ᵥ b ≠ 0 := by simpa [b] using hj
  refine ⟨spoke i (if ν i then -b else 0) b,?_⟩
  rw [face_dot,face_dot,vertex_spoke,vertex_spoke]
  cases h₁ : ω i <;> cases h₂ : ν i <;> simp_all [dotProduct_neg]

def Independent (a : G → ι → ℤ) := ∀ i j, i ≠ j → Separates (a i) (a j)

def faces (s : ℕ) (a : G → ι → ℤ) := fun r : Vertex s × G => face r.1 (a r.2)

omit [Fintype G] in
theorem Independent.faces (h : Independent a) (ha : ∀ i, a i ≠ 0) (s : ℕ) :
    Independent (Directions.faces s a) := by
  rintro ⟨ω,i⟩ ⟨ν,j⟩ hne
  by_cases hi : i = j
  · have hn : ω ≠ ν := fun h' => hne (Prod.ext h' hi)
    exact different_vertex (ha i) hn _
  exact (h i j hi).face ω ν

end Directions

end
end AffineElliott
end
