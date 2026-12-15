module

public import AffineElliott.PrimeFieldRoom

/-! # Removing a short lattice shift at small uniform cost -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open MeasureTheory
variable {ι : Type} [Fintype ι] {B C x : ℝ} {X Y : ℕ → ℝ} {q : ℕ}
    {f g : (ι → ℤ) → ℂ} {U V : ℕ → (ι → ℤ) → ℂ}
variable {F G : ℕ → (ι → ZMod q) → (ι → ℝ) → ℂ}
variable {M : ℕ} {η δ : ℝ} {w : ι → ℤ}

omit [Fintype ι] in
theorem support_move (hf : Function.HasFiniteSupport f) (t : ι → ℤ) :
    Function.HasFiniteSupport (fun p => f (p+t)) := by
  apply (hf.image (fun p => p-t)).subset
  intro p hp
  exact ⟨p+t,hp,add_sub_cancel_right _ _⟩

theorem Test.small_shift_two (h : Test X U F) (hX : Tendsto X atTop atTop) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, ∀ t : ι → ℤ, ‖scaled (X i) t‖ ≤ η →
      reduce q t = 0 → ∀ v : (ι → ℤ) → ℂ, (∀ p, ‖v p‖ ≤ 2) →
      ‖latticeMean (X i) (fun p => U i (p+t) * v p) -
        latticeMean (X i) (fun p => U i p * v p)‖ ≤ δ := by
  obtain ⟨η,hη,hs⟩ := h.small_shift hX (half_pos hδ)
  refine ⟨η,hη,?_⟩
  filter_upwards [hs,h.finite hX] with i hi hf t ht hr v hv
  have hv' (p) : ‖v p / 2‖ ≤ 1 := by
    rw [norm_div,Complex.norm_ofNat,div_le_one (by norm_num : (0:ℝ) < 2)]
    exact hv p
  have hh := hi t ht hr _ hv'
  have he : latticeMean (X i) (fun p => (U i (p+t)-U i p) * (v p/2)) =
      (latticeMean (X i) (fun p => U i (p+t) * v p) -
       latticeMean (X i) (fun p => U i p * v p)) / 2 := by
    rw [← latticeMean_sub (f:=fun p => U i (p+t) * v p) (g:=fun p => U i p * v p) _
      ((support_move hf t).mul_left v) (hf.mul_left v)]
    unfold latticeMean
    rw [div_right_comm _ ((X i:ℂ) ^ Fintype.card ι),div_eq_mul_inv (∑ᶠ p,
      (U i (p+t)*v p - U i p*v p)) 2, finsum_mul]
    exact congrArg (· / ((X i:ℂ)^Fintype.card ι)) (finsum_congr fun _ => by ring)
  rw [he,norm_div,Complex.norm_ofNat] at hh
  linarith

omit [Fintype ι] in
theorem scaled_line (w : ι → ℤ) (k : ℕ) (x : ℝ) :
    scaled x (k • w) = ((k:ℝ)/x) • scaled 1 w := by
  ext j
  simp only [scaled,Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,smul_eq_mul,div_one]
  ring

def fraction (η : ℝ) (w : ι → ℤ) := min 1 (η/(‖scaled 1 w‖+1))

theorem fraction_pos (hη : 0 < η) (w : ι → ℤ) : 0 < fraction η w :=
  lt_min zero_lt_one (by positivity)

theorem fraction_bound (hη : 0 < η) (hx : 0 < x) {k : ℕ} (hk : k < ⌊fraction η w * x⌋₊) :
    ‖scaled x (k • w)‖ ≤ η := by
  have hl : (k:ℝ) / x ≤ fraction η w :=
    (div_le_iff₀ hx).mpr ((Nat.cast_le.mpr hk.le).trans
      (Nat.floor_le (mul_nonneg (fraction_pos hη w).le hx.le)))
  have he : (k:ℝ) / x ≤ η/(‖scaled 1 w‖+1) := hl.trans (min_le_right ..)
  rw [scaled_line,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)/x)]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (by positivity : 0 ≤ (k:ℝ)/x)).trans ((le_div_iff₀ (by positivity)).mp he)

/-- A positive proportion of all translations can be used, uniformly
over the bounded function being tested. -/
theorem Test.short (h : Test X U F) (hX : Tendsto X atTop atTop)
    (hw : reduce q w = 0) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, ∃ H : ℕ, ρ*X i ≤ H ∧ (H:ℝ) ≤ X i ∧
      ∀ v : (ι → ℤ) → ℂ, (∀ p, ‖v p‖ ≤ 2) →
      (H:ℝ) * ‖latticeMean (X i) (fun p => U i p * v p)‖ ≤ (H:ℝ) * δ +
        ‖∑ k ∈ range H, latticeMean (X i) (fun p => U i (p + k • w) * v p)‖ := by
  obtain ⟨η,hη,hs⟩ := h.small_shift_two hX hδ
  have hr := fraction_pos hη w
  refine ⟨fraction η w/2,half_pos hr,?_⟩
  filter_upwards [hs,hX.eventually_gt_atTop 0,hX.eventually_ge_atTop (2/fraction η w)]
    with i hi hx hl
  let H := ⌊fraction η w*X i⌋₊
  have hl' := (div_le_iff₀ hr).mp hl
  have hH : fraction η w/2*X i ≤ (H:ℝ) := by
    unfold H
    linarith [Nat.lt_floor_add_one (fraction η w * X i)]
  refine ⟨H,hH,(Nat.floor_le (mul_nonneg hr.le hx.le)).trans
    (mul_le_of_le_one_left hx.le (min_le_left ..)),?_⟩
  intro v hv
  let L := latticeMean (X i) (fun p => U i p * v p)
  let R := fun k : ℕ => latticeMean (X i) (fun p => U i (p+k • w) * v p)
  have hh (k : ℕ) (hk : k ∈ range H) : ‖R k-L‖ ≤ δ := by
    apply hi _ (fraction_bound hη hx (mem_range.mp hk)) _ v hv
    rw [reduce_nsmul,hw,smul_zero]
  have he := (norm_sum_le _ _).trans (sum_le_sum hh)
  rw [sum_sub_distrib,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,norm_sub_rev] at he
  have h₁ := norm_le_norm_sub_add ((H:ℂ)*L) (∑ k ∈ range H, R k)
  rw [norm_mul,Complex.norm_natCast] at h₁
  exact h₁.trans (add_le_add he le_rfl)

end Directions

end
end AffineElliott
end
