module

public import AffineElliott.PatchTest

/-! # Transfer from a single uniform class to weighted lattice products -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open MeasureTheory
variable {ι : Type} [Fintype ι] {u : ι → ℤ} {P : Patch} {x c C : ℝ} {p : ℕ}
    {X : ℕ → ℝ} {M : ℕ} {U : ℕ → (ι → ℤ) → ℂ}
    {F : ℕ → (ι → ZMod M) → (ι → ℝ) → ℂ}
variable {J : Type} [Fintype J] {v : J → ι → ℤ} {g : ℕ → J → ℤ → ℂ} {f : ℕ → ℕ → ℂ}

theorem Patch.index_data (P : Patch) (hx : 4 ≤ x) {n : ι → ℤ} (he : P.contains u x n) :
    index P (u ⬝ᵥ n) ∈ closedDyad x ∧
    P.p * (u ⬝ᵥ n).toNat = P.h * index P (u ⬝ᵥ n) + P.r := by
  obtain ⟨m,hm,hm'⟩ := P.contains_index hx he
  rw [index_eq hm']
  have hh : 0 ≤ u ⬝ᵥ n := by
    apply nonneg_of_mul_nonneg_right _ (by exact_mod_cast P.prime.pos : 0 < (P.p:ℤ))
    rw [hm']
    positivity
  refine ⟨hm,?_⟩
  have h : (P.p:ℤ)*((u ⬝ᵥ n).toNat:ℤ) = P.h*m+P.r := by rwa [Int.toNat_of_nonneg hh]
  exact_mod_cast h

theorem patch_vanish (hX : Tendsto X atTop atTop) (hM : 0 < M) (ht : Test X U F)
    (hu : u ≠ 0) (hv : ∀ j, Separates u (v j)) (hp : ∀ᶠ i in atTop, OnPatch P u (X i) (U i))
    (hg : ∀ᶠ i in atTop, ∀ j z, ‖g i j z‖ ≤ 1)
    (hf : CubeSmall X (Fintype.card J+1) f)
    (hb : ∀ᶠ i in atTop, ∀ m, ‖f i m‖ ≤ 2) :
    Tendsto (fun i => latticeMean (X i) (fun n => U i n *
      (f i (index P (u ⬝ᵥ n)) * ∏ j, g i j (v j ⬝ᵥ n)))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨A,hA,h⟩ := line_control hX hM ht hu hv hp (half_pos hε)
  filter_upwards [h,hg,hb,hf.bound (div_pos (half_pos hε) hA)] with i hi hg' hb' hf'
  rw [dist_zero_right]
  apply (hi _ hb' _ hg').trans_lt
  have hh := (lt_div_iff₀' hA).mp hf'
  linarith

theorem quiet_patch (hX : Tendsto X atTop atTop) (hM : 0 < M) (ht : Test X U F)
    (hu : u ≠ 0) (hv : ∀ j, Separates u (v j)) (P : Patch)
    (hg : ∀ᶠ i in atTop, ∀ j z, ‖g i j z‖ ≤ 1) (hf : Quiet X f) :
    Tendsto (fun i => latticeMean (X i) (fun n => part P u X U i n *
      (f i (u ⬝ᵥ n).toNat * ∏ j, g i j (v j ⬝ᵥ n)))) atTop (𝓝 0) := by
  obtain ⟨D,hD,⟨B,hB,hb⟩,he⟩ := hf P (Fintype.card J+1)
  have hb' : ∀ᶠ i in atTop, ∀ n, ‖(B:ℂ)⁻¹ * D i n‖ ≤ 2 := by
    filter_upwards [hb] with i hi n
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hB.le]
    exact (inv_mul_le_one_of_le₀ (hi n) hB.le).trans (by norm_num)
  have hD' := hD.scale (u:=fun _ => (B:ℂ)⁻¹) (inv_pos.mpr hB)
    (Eventually.of_forall (fun _ => by simp [abs_of_pos hB]))
  have hh := patch_vanish hX (Nat.mul_pos hM P.pos) (ht.part P hu) hu hv
    (part_on P u U hX) hg hD' hb'
  have ht' := hh.mul_const (B:ℂ)
  rw [zero_mul] at ht'
  apply ht'.congr'
  filter_upwards [he,hX.eventually_ge_atTop 4] with i hi hx
  unfold latticeMean
  rw [div_mul_eq_mul_div,finsum_mul]
  refine congrArg (· / ((X i:ℂ)^Fintype.card ι)) (finsum_congr ?_)
  intro n
  by_cases hn : part P u X U i n = 0
  · simp [hn]
  obtain ⟨hm,he'⟩ := P.index_data hx (part_mem hn).2
  dsimp only
  rw [hi _ _ hm he']
  have hB' : (B:ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  field_simp

theorem quiet_line (hX : Tendsto X atTop atTop) (hM : 0 < M) (ht : Test X U F)
    (hu : u ≠ 0) (hv : ∀ j, Separates u (v j)) (hc : 0 < c) (hl : InBand X U u c C)
    (hg : ∀ᶠ i in atTop, ∀ j z, ‖g i j z‖ ≤ 1) (hf : Quiet X f) :
    Tendsto (fun i => latticeMean (X i) (fun n => U i n *
      (f i (u ⬝ᵥ n).toNat * ∏ j, g i j (v j ⬝ᵥ n)))) atTop (𝓝 0) := by
  obtain ⟨Ω,hΩ⟩ := patches hc C
  have h := tendsto_finsetSum Ω (fun P _ => quiet_patch hX hM ht hu hv P hg hf)
  rw [sum_const_zero] at h
  apply h.congr'
  filter_upwards [hl,ht.finite hX] with i hi hi'
  exact (partition_mean (fun n hn => hΩ ι u n (X i) (hi n hn)) hi' _).symm

end Directions

end
end AffineElliott
end
