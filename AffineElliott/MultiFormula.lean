module

public import AffineElliott.JointModel

/-! # The joint Haar formula in Theorem 9.1 -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open MeasureTheory
variable {ι G : Type} [Fintype ι] [Fintype G] {K : Set (ι → ℝ)} {u : G → ι → ℤ}
    {L : G → Parallel} {M d : ℕ} {α B δ x : ℝ} {X : ℕ → ℝ}
    {S : ℕ → SiteData L} {E : ℕ → FitData L} {w : ℕ → (ι → ZMod M) → ℂ}

theorem mask_sum (hK : Body K) (hx : 0 < x) (w : (ι → ZMod M) → ℂ)
    (D : (ι → ℤ) → ℂ) :
    latticeMean x (fun n => mask K x w n * D n) =
      (∑ n ∈ points K x, w (reduce M n) * D n) / (x:ℂ)^Fintype.card ι := by
  have hh : Function.support (fun n => mask K x w n * D n) ⊆ (points K x : Set (ι → ℤ)) :=
    fun n hn => (hK.mem_points hx).mpr (mask_mem (left_ne_zero_of_mul hn))
  rw [latticeMean,finsum_eq_sum_of_support_subset _ hh]
  exact congrArg (· / (x:ℂ)^Fintype.card ι) (sum_congr rfl fun n hn => by
    rw [mask,ite_eq_left ((hK.mem_points hx).mp hn)])

theorem mean_models (hG : Input L) (h : Geometry K u) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (hB : 1 ≤ B) (hX : Tendsto X atTop atTop)
    (hs : Growing L X S α) (hw : BoundedWeight w)
    (he : ∀ᶠ i in atTop, Fitted L (S i) (E i) (X i) B) :
    Tendsto (fun i => (∑ n ∈ points K (X i), productRow L u (S i) (w i) n) /
        (X i:ℂ)^Fintype.card ι -
      avg X (fun l => mask K (X l) (w l)) (fun l => lines u (models L (X l) α (S l) (E l))) i)
      atTop (𝓝 0) := by
  have hh := avg_change h.body hX hM (h.body.test hw X)
    (Eventually.of_forall fun _ _ hn => mask_mem hn) h.independent h.positive (rows_disk S)
    (models_disk hu hX hs E) (fun j => quiet_difference (hG j) (L j).forms hα hu hB hX (hs j)
      (e:=fun i => E i j) (he.mono fun _ hi => hi j))
  apply hh.congr'
  filter_upwards [hX.eventually_gt_atTop 0] with i hi
  exact congrArg (· - _) (mask_sum h.body hi (w i) (lines u (rows L (S i))))

theorem multi_formula (hG : Input L) [NeZero M] (h : Geometry K u)
    (hα : 0 < α) (hu : α ≤ 1) (hB : 1 ≤ B) (hX : Tendsto X atTop atTop)
    (hs : Growing L X S α) (hw : BoundedWeight w)
    (he : ∀ᶠ i in atTop, Fitted L (S i) (E i) (X i) B) :
    Tendsto (fun i => (∑ n ∈ points K (X i), productRow L u (S i) (w i) n) /
        (X i:ℂ)^Fintype.card ι -
      scalar L (X i) α (S i) (E i) * (∫ z in K, motion L u (X i) (E i) z) *
        jointHaar L u (rebased L (X i) α (S i) (E i)) (E i) (splitScale (X i) 1) (w i))
      atTop (𝓝 0) := by
  have h₁ := mean_models hG h (NeZero.pos M) hα hu hB hX hs hw he
  have h₂ := model_formula h hu (zero_le_one.trans hB) hX hs hw he
  simpa only [zero_add,sub_add_sub_cancel] using h₁.add h₂

end Directions

end
end AffineElliott
end
