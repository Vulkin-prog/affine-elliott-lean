module

public import AffineElliott.ResidueCells

/-! # Normalized averages of compactly supported lattice weights -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open MeasureTheory
variable {ι : Type} [Fintype ι] {B C x : ℝ} {X Y : ℕ → ℝ} {q : ℕ}
    {f g : (ι → ℤ) → ℂ} {U V : ℕ → (ι → ℤ) → ℂ}

def scaled (x : ℝ) (p : ι → ℤ) : ι → ℝ := fun j => (p j:ℝ)/x

def reduce (q : ℕ) (p : ι → ℤ) := fun j => (p j : ZMod q)

def zbox (ι : Type) [Fintype ι] (N : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(N:ℤ)) (N:ℤ)

theorem mem_zbox {N : ℕ} {p : ι → ℤ} : p ∈ zbox ι N ↔ ∀ j, |p j| ≤ (N:ℤ) := by
  simp only [zbox,Fintype.mem_piFinset,mem_Icc,abs_le]

theorem card_zbox (ι : Type) [Fintype ι] (N : ℕ) :
    #(zbox ι N) = (2*N+1)^Fintype.card ι := by
  have he : ((N:ℤ)+1 - -(N:ℤ)).toNat = 2*N+1 := by omega
  simp only [zbox,Fintype.card_piFinset,Int.card_Icc,he,prod_const,card_univ]

theorem card_zbox_le (ι : Type) [Fintype ι] (hB : 0 ≤ B) (hx : 1 ≤ x) :
    (#(zbox ι ⌊B*x⌋₊):ℝ) ≤ (2*B+1)^Fintype.card ι * x^Fintype.card ι := by
  rw [card_zbox,← mul_pow]
  push_cast
  have h := zero_le_one.trans hx
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le (mul_nonneg hB h)]) _

omit [Fintype ι] in
theorem scaled_add (x : ℝ) (p t : ι → ℤ) :
    scaled x (p+t) = scaled x p + scaled x t := by
  ext j
  simp [scaled,add_div]

omit [Fintype ι] in
theorem scaled_neg (x : ℝ) (p : ι → ℤ) : scaled x (-p) = -scaled x p := by
  ext j
  simp [scaled,neg_div]

theorem scaled_bound {p : ι → ℤ} (hx : 0 < x) (hB : 0 ≤ B) :
    ‖scaled x p‖ ≤ B ↔ p ∈ zbox ι ⌊B*x⌋₊ := by
  rw [mem_zbox,pi_norm_le_iff_of_nonneg hB]
  apply forall_congr'
  intro j
  simp only [scaled,Real.norm_eq_abs,abs_div,abs_of_pos hx,div_le_iff₀ hx,← Int.cast_abs]
  rw [← Int.natCast_natAbs,Int.cast_natCast,Nat.cast_le, Nat.le_floor_iff (mul_nonneg hB hx.le)]

def Confined (x B : ℝ) (f : (ι → ℤ) → ℂ) := ∀ p, f p ≠ 0 → ‖scaled x p‖ ≤ B

theorem Confined.subset (hf : Confined x B f) (hx : 0 < x) (hB : 0 ≤ B) :
    Function.support f ⊆ (zbox ι ⌊B*x⌋₊ : Set (ι → ℤ)) :=
  fun _ hp => (scaled_bound hx hB).mp (hf _ hp)

theorem Confined.finite (hf : Confined x B f) (hx : 0 < x) (hB : 0 ≤ B) :
    Function.HasFiniteSupport f :=
  (zbox _ _).finite_toSet.subset (hf.subset hx hB)

theorem Confined.mul (hf : Confined x B f) (g : (ι → ℤ) → ℂ) :
    Confined x B (fun p => f p * g p) :=
  fun p hp => hf p (left_ne_zero_of_mul hp)

theorem Confined.sub (hf : Confined x B f) (hg : Confined x C g) :
    Confined x (max B C) (fun p => f p - g p) := by
  intro p hp
  by_cases h : f p = 0
  · exact (hg _ (by simpa [h] using hp)).trans (le_max_right ..)
  exact (hf _ h).trans (le_max_left ..)

def latticeMean (x : ℝ) (f : (ι → ℤ) → ℂ) :=
  (∑ᶠ p, f p) / (x:ℂ)^Fintype.card ι

theorem latticeMean_congr (h : ∀ p, f p = g p) (x : ℝ) : latticeMean x f = latticeMean x g :=
  congrArg _ (funext h)

theorem latticeMean_sub (x : ℝ) (hf : Function.HasFiniteSupport f) (hg : Function.HasFiniteSupport g) :
    latticeMean x (fun p => f p-g p) = latticeMean x f - latticeMean x g := by
  rw [latticeMean,latticeMean,latticeMean,finsum_sub_distrib hf hg,sub_div]

theorem latticeMean_shift (x : ℝ) (f : (ι → ℤ) → ℂ) (t : ι → ℤ) :
    latticeMean x (fun p => f (p+t)) = latticeMean x f := by
  unfold latticeMean
  rw [show (∑ᶠ p, f (p+t)) = ∑ᶠ p, f p from finsum_comp_equiv (Equiv.addRight t)]

theorem latticeMean_sum {σ : Type} (x : ℝ) (J : Finset σ) (F : σ → (ι → ℤ) → ℂ)
    (h : ∀ j ∈ J, Function.HasFiniteSupport (F j)) :
    latticeMean x (fun p => ∑ j ∈ J, F j p) = ∑ j ∈ J, latticeMean x (F j) := by
  simp only [latticeMean,← sum_div]
  exact congrArg (· / (x:ℂ)^Fintype.card ι) (finsum_sum_comm J (fun p j => F j p) h)

theorem latticeMean_bound (hx : 1 ≤ x) (hB : 0 ≤ B) (hf : Confined x B f)
    (hC : 0 ≤ C) (hu : ∀ p, ‖f p‖ ≤ C) :
    ‖latticeMean x f‖ ≤ (2*B+1)^Fintype.card ι * C := by
  have h₀ := zero_lt_one.trans_le hx
  rw [latticeMean,finsum_eq_sum_of_support_subset _ (hf.subset h₀ hB),norm_div,
    norm_pow,Complex.norm_real,Real.norm_of_nonneg h₀.le,div_le_iff₀ (by positivity)]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun p _ => hu p)).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (card_zbox_le ι hB hx) hC).trans_eq (by ring)

end Directions

end
end AffineElliott
end
