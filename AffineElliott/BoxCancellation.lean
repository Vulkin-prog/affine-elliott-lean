module

public import AffineElliott.ResidueBox

/-! # Small box sums force weak cancellation at the base of a cube -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
variable {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {q s N : ℕ}
    {X R : ℕ → ℝ} {x δ η : ℝ} {A : ℕ → (ι → ℤ) → ℂ}

theorem box_count (ι : Type) [Fintype ι] (hx : 0 ≤ x) :
    x ^ Fintype.card ι ≤ ((zbox ι ⌊x⌋₊).card:ℝ) := by
  rw [card_zbox]
  push_cast
  exact pow_le_pow_left₀ hx (by linarith [Nat.lt_floor_add_one x, Nat.cast_nonneg (α:=ℝ) ⌊x⌋₊]) _

theorem scaled_diagonal (s : ℕ) {t : ι → ℤ} (hx : 0 < x) (hq : 0 < q) (hη : 0 < η)
    (ht : t ∈ zbox ι ⌊η/q*x⌋₊) :
    ‖scaled x (q • diagonal s t)‖ ≤ η := by
  rw [pi_norm_le_iff_of_nonneg hη.le]
  have hh := (scaled_bound hx (div_pos hη (Nat.cast_pos.mpr hq)).le).mpr ht
  rw [pi_norm_le_iff_of_nonneg (div_pos hη (Nat.cast_pos.mpr hq)).le] at hh
  rintro ⟨i,j⟩
  change ‖((q • (baseCoord s (t j) i):ℤ):ℝ)/x‖ ≤ η
  cases i with
  | none =>
    have h := (le_div_iff₀' (by positivity : (0:ℝ) < q)).mp (hh j)
    simpa [baseCoord,scaled,mul_div_assoc,Real.norm_eq_abs,abs_mul] using h
  | some _ => simpa [baseCoord] using hη.le

omit [Fintype ι] in
theorem start_add (s : ℕ) (n : Axes s ι → ℤ) (q : ℕ) (t : ι → ℤ) :
    start (n+q • diagonal s t) = start n + q • t := rfl

theorem BoxSmall.start_zero (hb : BoxSmall K X A) (hX : Tendsto X atTop atTop)
    (ha : ∀ᶠ i in atTop, ∀ n, ‖A i n‖ ≤ 1) (hq : 0 < q)
    {U : ℕ → (Axes s ι → ℤ) → ℂ}
    {F : ℕ → (Axes s ι → ZMod q) → (Axes s ι → ℝ) → ℂ} (ht : Test X U F) :
    Tendsto (avg X U (fun i n => extendByZero K (X i) (A i) (start n))) atTop (𝓝 0) := by
  apply ht.cancel (σ:=ι → ℤ) hX
  · filter_upwards [ha] with i hi n
    unfold extendByZero
    split
    · exact hi _
    simp
  intro η δ hη hδ
  let c : ℝ := η/q
  have hc : 0 < c := div_pos hη (by positivity)
  filter_upwards [hX.eventually_gt_atTop 0,hb q hq (c^Fintype.card ι*δ) (by positivity)]
    with i hx hi
  let N := ⌊c*X i⌋₊
  refine ⟨zbox ι N,⟨0,mem_zbox.mpr fun j => by simp⟩,
    (fun t => q • diagonal s t),fun k hk => ⟨scaled_diagonal s hx hq hη hk,?_⟩,?_⟩
  · rw [reduce_nsmul,ZMod.natCast_self,zero_smul]
  intro n
  simp only [start_add,← box_sum K (X i) hq (start n) N (A i)]
  apply (hi (start n) (q*N)).trans
  rw [mul_right_comm,← mul_pow]
  exact mul_le_mul_of_nonneg_right (box_count ι (mul_pos hc hx).le) hδ.le

end Directions

end
end AffineElliott
end
