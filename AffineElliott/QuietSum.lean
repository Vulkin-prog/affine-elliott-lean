module

public import AffineElliott.SignExclusion
public import AffineElliott.LocalObservations

/-! # Summing the Liouville components on arbitrary affine patches -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
variable {X : ℕ → ℝ} {f g : ℕ → ℕ → ℂ}

theorem Quiet.add (hf : Quiet X f) (hg : Quiet X g) :
    Quiet X (fun i n => f i n + g i n) := by
  intro P d
  obtain ⟨V,hV,⟨A,hA,ha⟩,he⟩ := hf P d
  obtain ⟨W,hW,⟨B,hB,hb⟩,he'⟩ := hg P d
  refine ⟨_,hV.add hW,⟨A+B,add_pos hA hB,?_⟩,?_⟩
  · filter_upwards [ha,hb] with i hi hi' n
    exact (norm_add_le _ _).trans (add_le_add (hi n) (hi' n))
  filter_upwards [he,he'] with i hi hi' n m hm ht
  rw [hi n m hm ht,hi' n m hm ht]

theorem Quiet.zero (X : ℕ → ℝ) : Quiet X (fun _ _ => 0) := by
  intro P d
  refine ⟨fun _ _ => 0,?_,⟨1,zero_lt_one,by simp⟩,by simp⟩
  simp [CubeSmall,globalGowers,blockGowers_zero]

theorem Quiet.sum {E : Type} [Fintype E] {F : E → ℕ → ℕ → ℂ} (h : ∀ e, Quiet X (F e)) :
    Quiet X (fun i n => ∑ e, F e i n) := by
  suffices ∀ I : Finset E, Quiet X (fun i n => ∑ e ∈ I, F e i n) from this univ
  intro I
  induction I using Finset.induction_on with
  | empty => simpa using Quiet.zero X
  | @insert e I he ih => simpa only [sum_insert he] using (h e).add ih

theorem Quiet.congr (hf : Quiet X f) (hX : Tendsto X atTop atTop)
    (he : ∀ᶠ n in atTop, ∀ i, f i n = g i n) : Quiet X g := by
  intro P d
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  obtain ⟨V,hV,hb,ht⟩ := hf P d
  refine ⟨V,hV,hb,?_⟩
  filter_upwards [ht,hX.eventually_ge_atTop ((P.p*N:ℕ):ℝ)] with i hi hx n m hm hn
  have hl : P.p*N ≤ m := Nat.cast_le.mp (hx.trans (Nat.ceil_le.mp (mem_Icc.mp hm).1))
  have h : N ≤ n := by
    apply le_of_mul_le_mul_left _ P.prime.pos
    rw [hn]
    exact hl.trans ((Nat.le_mul_of_pos_left _ P.pos).trans (Nat.le_add_right _ _))
  rw [← hN _ h i,hi n m hm hn]

theorem lin_large {a : ℕ} (ha : 0 < a) (b : ℤ) : ∀ᶠ n in atTop, 0 < lin a b n := by
  filter_upwards [eventually_gt_atTop b.natAbs] with n hn
  have := hn.trans_le (Nat.le_mul_of_pos_left n ha)
  unfold lin
  rw [← Nat.cast_mul]
  omega

end Directions

end
end AffineElliott
end
