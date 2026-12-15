module

public import AffineElliott.BoxCancellation

/-! # Retaining the periodic weight at the initial vertex -/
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

def remainingWeight (s : ℕ) (w : (ι → ZMod M) → ℂ) (r : Axes s ι → ZMod M) :=
  ∏ ω ∈ univ.erase (origin s), conjugationPower (booleanWeight ω) (w (vertex ω r))

omit [Fintype ι] in
theorem split_weight (s : ℕ) (w : (ι → ZMod M) → ℂ) (r : Axes s ι → ZMod M) :
    cubeWeight s w r = w (start r) * remainingWeight s w r := by
  rw [cubeWeight,cubeTensor,← mul_prod_erase _ _ (mem_univ (origin s)),vertex_origin]
  have h : booleanWeight (origin s) = 0 := by simp [booleanWeight,origin]
  simp [h,conjugationPower,remainingWeight]

theorem row_disk (hf : OnDisk f) (hw : BoundedWeight w) (u : G → ι → ℤ) :
    ∀ᶠ i in atTop, ∀ n, ‖row u (f i) (w i) n‖ ≤ 1 := by
  filter_upwards [hf,hw] with i hi hi' n
  rw [row,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hi' _)).trans
    (prod_unit_bound fun j _ => hi j _)

omit [Fintype ι] in
theorem remaining_bound (hw : BoundedWeight w) (s : ℕ) :
    BoundedWeight (fun i => remainingWeight s (w i)) :=
  hw.mono fun _ hi _ => prod_unit_bound fun _ _ => (conjugationPower_norm _ _).trans_le (hi _)

omit [Fintype ι] in
theorem cube_bound (hw : BoundedWeight w) (s : ℕ) :
    BoundedWeight (fun i => cubeWeight s (w i)) :=
  hw.mono fun _ hi _ => tensor_disk fun _ => hi _

theorem base_silent (hK : Body K) (hX : Tendsto X atTop atTop) (hM : 0 < M)
    (hw : BoundedWeight w) (hf : OnDisk f)
    (hb : BoxSmall K X (fun i => row u (f i) (w i))) (s : ℕ) :
    Silent (cubes K s) X (fun i => cubeWeight s (w i))
      (fun i p => lines u (f i) (start p)) := by
  intro q hq H U ht hs
  have hh := hb.start_zero hX (row_disk hf hw u) (Nat.mul_pos hq hM)
    (ht.periodic (remaining_bound hw s))
  apply hh.congr'
  filter_upwards [hs,hX.eventually_gt_atTop 0] with i hi hx
  apply latticeMean_congr
  intro n
  by_cases hn : U i n = 0
  · simp [markedTest,hn]
  have hm : start n ∈ points K (X i) := by
    rw [hK.mem_points hx]
    have h := mem_cubes.mp (hi n hn) (origin s)
    rwa [vertex_scaled,vertex_origin] at h
  have he : start (reduce M n) = reduce M (start n) := rfl
  dsimp only [markedTest]
  rw [extendByZero,ite_eq_left hm,row,split_weight,he]
  ring

end Directions

end
end AffineElliott
end
