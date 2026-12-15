module

public import AffineElliott.RegionTriangle

/-! # All-order Gowers cancellation from one uniform class -/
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
variable {f g : ℕ → G → ℕ → ℂ} {j : G}

def lines (a : G → ι → ℤ) (f : G → ℕ → ℂ) (p : ι → ℤ) :=
  ∏ j, f j (a j ⬝ᵥ p).toNat

def row (a : G → ι → ℤ) (f : G → ℕ → ℂ) (w : (ι → ZMod M) → ℂ) (p : ι → ℤ) :=
  w (reduce M p) * lines a f p

def OnDisk (f : ℕ → G → ℕ → ℂ) := ∀ᶠ i in atTop, ∀ j n, ‖f i j n‖ ≤ 1

def BoundedWeight (w : ℕ → (ι → ZMod M) → ℂ) := ∀ᶠ i in atTop, ∀ r, ‖w i r‖ ≤ 1

abbrev Other {G : Type} (j : G) := {l : G // l ≠ j}

theorem prod_single (j : G) (F : G → ℂ) : (∏ i, F i) = F j * ∏ i : Other j, F i.val := by
  rw [← mul_prod_erase _ _ (mem_univ j)]
  rw [prod_subtype (univ.erase j) (p:=fun i => i ≠ j) (by simp) F]

theorem quiet_product (hK : Body K) (hX : Tendsto X atTop atTop)
    (hM : 0 < M) (hw : BoundedWeight w) (ha : Independent a) (hp : Positive K (a j))
    (hb : OnDisk f) (hf : Quiet X (fun i => f i j)) :
    Tendsto (fun i => latticeMean (X i) (fun n => mask K (X i) (w i) n * lines a (f i) n))
      atTop (𝓝 0) := by
  obtain ⟨c,C,hc,h⟩ := hp.band hK
  have he : InBand X (fun i => mask K (X i) (w i)) (a j) c C :=
    Eventually.of_forall fun i n hn => h _ (mask_mem hn)
  have hi (l : Other j) := ha j l.val l.property.symm
  let g := fun i (l : Other j) (z : ℤ) => f i l.val z.toNat
  have hg : ∀ᶠ i in atTop, ∀ l z, ‖g i l z‖ ≤ 1 := hb.mono fun i hi' l z => hi' _ _
  have hh := quiet_line hX hM (hK.test hw X) (hp.nonzero hK) hi hc he hg hf
  apply hh.congr
  intro i
  apply latticeMean_congr
  intro n
  rw [lines,prod_single j]

def atFaces (s : ℕ) (f : G → ℕ → ℂ) (r : Vertex s × G) (n : ℕ) :=
  conjugationPower (booleanWeight r.1) (f r.2 n)

omit [Fintype G] in
theorem faces_disk (hf : OnDisk f) (s : ℕ) : OnDisk (fun i => atFaces s (f i)) := by
  filter_upwards [hf] with i hi r n
  exact (conjugationPower_norm _ _).trans_le (hi _ _)

theorem face_lines (a : G → ι → ℤ) (f : G → ℕ → ℂ) (p : Axes s ι → ℤ) :
    cubeTensor (fun ω => lines a f (vertex ω p)) = lines (faces s a) (atFaces s f) p := by
  simp only [lines,Fintype.prod_prod_type,faces,atFaces,face_dot,cubeTensor,map_prod]

theorem row_moment (K : Set (ι → ℝ)) (s : ℕ) (x : ℝ)
    (a : G → ι → ℤ) (f : G → ℕ → ℂ) (w : (ι → ZMod M) → ℂ) :
    cubeMoment K s x (row a f w) = latticeMean x (fun p =>
      mask (cubes K s) x (cubeWeight s w) p * lines (faces s a) (atFaces s f) p) := by
  unfold cubeMoment mixedMoment
  apply latticeMean_congr
  intro p
  rw [mask]
  split
  · simp only [row,tensor_mul,face_lines,cubeWeight,vertex_mod]
  rw [zero_mul]

/-- A single class with vanishing univariate norms on all patches
forces vanishing of the whole multidimensional norm. -/
theorem quiet_region (hK : Body K) (hX : Tendsto X atTop atTop)
    (hM : 0 < M) (hw : BoundedWeight w) (ha : Independent a) (hp : ∀ j, Positive K (a j))
    (hb : OnDisk f) (hf : Quiet X (fun i => f i j)) (s : ℕ) :
    RegionSmall K X s (fun i => row a (f i) (w i)) := by
  have hd : BoundedWeight (fun i => cubeWeight (s+1) (w i)) :=
    hw.mono fun _ hi _ => tensor_disk (fun _ => hi _)
  have he : Quiet X (fun i => atFaces (s+1) (f i) (origin (s+1),j)) := by
    unfold atFaces
    simp [origin,booleanWeight,conjugationPower]
    exact hf
  have h := quiet_product (hK.cubes (s+1)) hX hM hd
    (ha.faces (fun i => (hp i).nonzero hK) (s+1)) (j:=(origin (s+1),j))
    ((hp j).face _) (faces_disk hb _) he
  apply hK.norm_limit hX
  exact h.congr fun i => (row_moment _ _ _ _ _ _).symm

end Directions

end
end AffineElliott
end
