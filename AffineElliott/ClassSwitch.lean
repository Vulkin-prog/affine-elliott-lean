module

public import AffineElliott.ProductTransfer

/-! # Telescoping in the intrinsic norm over parallel classes -/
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

theorem Quiet.half {f : ℕ → ℕ → ℂ} (h : Quiet X f) :
    Quiet X (fun i n => (1/2:ℂ) * f i n) := by
  intro P d
  obtain ⟨V,hv,⟨B,hB,hb⟩,he⟩ := h P d
  have hu : ‖(1/2:ℂ)‖ ≤ 1 := by norm_num
  refine ⟨_,hv.scale (u:=fun _ => (1/2:ℂ)) zero_lt_one (Eventually.of_forall fun _ => hu),⟨B,hB,?_⟩,?_⟩
  · filter_upwards [hb] with i hi n
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (hi n)
  filter_upwards [he] with i hi n m hm hnm
  rw [hi n m hm hnm]

theorem one_change (hK : Body K) (hX : Tendsto X atTop atTop)
    (hM : 0 < M) (hw : BoundedWeight w) (ha : Independent a) (hp : ∀ j, Positive K (a j))
    (hf : OnDisk f) (hg : OnDisk g) (hq : Quiet X (fun i n => f i j n - g i j n))
    (he : ∀ i l, l ≠ j → f i l = g i l) (s : ℕ) :
    RegionSmall K X s (fun i p => row a (f i) (w i) p - row a (g i) (w i) p) := by
  let D := fun i l n => if l = j then (1/2:ℂ) * (f i l n-g i l n) else f i l n
  have hd : OnDisk D := by
    filter_upwards [hf,hg] with i h₁ h₂ l n
    unfold D
    split
    · rw [norm_mul]
      have h := (norm_sub_le (f i l n) (g i l n)).trans (add_le_add (h₁ l n) (h₂ l n))
      norm_num
      linarith
    exact h₁ _ _
  have h₀ : Quiet X (fun i => D i j) := by
    unfold D
    simpa only [ite_true] using hq.half
  have h := quiet_region hK hX hM hw ha hp hd h₀ s
  apply (h.add h).congr
  apply Eventually.of_forall
  intro i p
  have hev (l : Other j) : D i l.val = f i l.val :=
    funext fun _ => ite_eq_right l.property
  have hem (l : Other j) : g i l.val = f i l.val := (he i l.val l.property).symm
  simp only [row,lines,prod_single j,hev,hem]
  rw [show D i j = fun n => (1/2:ℂ) * (f i j n-g i j n) by simp [D]]
  ring

theorem product_change (hK : Body K) (hX : Tendsto X atTop atTop)
    (hM : 0 < M) (hw : BoundedWeight w) (ha : Independent a) (hp : ∀ j, Positive K (a j))
    (hf : OnDisk f) (hg : OnDisk g) (hq : ∀ j, Quiet X (fun i n => f i j n - g i j n))
    (s : ℕ) :
    RegionSmall K X s (fun i p => row a (f i) (w i) p - row a (g i) (w i) p) := by
  let W := fun (S : Finset G) i j => if j ∈ S then g i j else f i j
  have hd (S) : OnDisk (W S) := by
    filter_upwards [hf,hg] with i hi hi' j n
    unfold W
    split
    · exact hi' j n
    exact hi j n
  have hh (S : Finset G) : RegionSmall K X s
      (fun i p => row a (f i) (w i) p - row a (W S i) (w i) p) := by
    induction S using Finset.induction_on with
    | empty =>
      simpa [W] using region_same K X (fun i => row a (f i) (w i)) s
    | @insert j S hj ih =>
      apply ih.chain
      apply one_change (j:=j) hK hX hM hw ha hp (hd S) (hd (insert j S)) _ _ s
      · simpa only [W,ite_eq_right hj,mem_insert_self,ite_true] using hq j
      intro i l hl
      simp [W,hl]
  simpa only [W,mem_univ,ite_true] using hh univ

end Directions

end
end AffineElliott
end
