module

public import AffineElliott.ShiftBox
public import AffineElliott.JointResidue

/-! # Boxes in a single coordinatewise residue class -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
variable {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {q s N : ℕ}
    {X R : ℕ → ℝ} {x δ η : ℝ} {A : ℕ → (ι → ℤ) → ℂ}

/-- Intersect the dilate with a closed, axis-parallel box and a single vector of residues. -/
def box (K : Set (ι → ℝ)) (x : ℝ) (q : ℕ) (p : ι → ℤ) (r : ℕ) :=
  (points K x).filter fun n => (∀ j, |n j-p j| ≤ (r:ℤ)) ∧ reduce q n = reduce q p

def Found (K : Set (ι → ℝ)) (x B : ℝ) (A : (ι → ℤ) → ℂ) :=
  ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ B ∧ ∃ (p : ι → ℤ) (r : ℕ),
    x^Fintype.card ι ≤ B * ‖∑ n ∈ box K x q p r, A n‖

def BoxSmall (K : Set (ι → ℝ)) (X : ℕ → ℝ) (A : ℕ → (ι → ℤ) → ℂ) :=
  ∀ q : ℕ, 0 < q → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∀ p r,
    ‖∑ n ∈ box K (X i) q p r, A i n‖ ≤ δ * (X i)^Fintype.card ι

theorem small_boxes (hX : Tendsto X atTop atTop) (hR : Tendsto R atTop atTop)
    (hn : ∀ᶠ i in atTop, ¬ Found K (X i) (R i) (A i)) : BoxSmall K X A := by
  intro q hq δ hδ
  filter_upwards [hn,hX.eventually_gt_atTop 0,hR.eventually_ge_atTop (q:ℝ),
    hR.eventually_ge_atTop (1/δ)] with i hi hx hb hr p r
  by_contra! h
  apply hi
  refine ⟨q,hq,hb,p,r,?_⟩
  have h₁ := (div_le_iff₀ hδ).mp hr
  exact (le_mul_of_one_le_left (by positivity) h₁).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left h.le ((by positivity : 0 ≤ 1/δ).trans hr)))

omit [Fintype ι] in
theorem grid_inj (p : ι → ℤ) (hq : 0 < q) :
    Function.Injective (fun t => p + q • t) := by
  intro t u h
  have hh := add_left_cancel h
  funext j
  apply mul_left_cancel₀ (show (q:ℤ) ≠ 0 by positivity)
  simpa using congrFun hh j

theorem box_eq (K : Set (ι → ℝ)) (x : ℝ) (hq : 0 < q) (p : ι → ℤ) (N : ℕ) :
    box K x q p (q*N) =
    ((zbox ι N).image fun t => p + q • t).filter (fun n => n ∈ points K x) := by
  ext n
  simp only [box,mem_filter,mem_image]
  constructor
  · rintro ⟨hn,hb,hr⟩
    have h (j) : (q:ℤ) ∣ n j - p j :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun hr.symm j)
    choose t ht using h
    refine ⟨⟨t,mem_zbox.mpr ?_,?_⟩,hn⟩
    · intro j
      have h₁ := hb j
      rw [ht,abs_mul,abs_of_pos (by positivity : (0:ℤ) < q),Nat.cast_mul] at h₁
      exact le_of_mul_le_mul_left h₁ (by positivity)
    funext j
    change p j + q • t j = n j
    rw [nsmul_eq_mul,← ht]
    omega
  rintro ⟨⟨t,ht,rfl⟩,hn⟩
  refine ⟨hn,?_,?_⟩
  · intro j
    change |p j + q • t j - p j| ≤ ((q*N:ℕ):ℤ)
    rw [nsmul_eq_mul,add_sub_cancel_left,abs_mul,
      abs_of_pos (by positivity : (0:ℤ) < q),Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (mem_zbox.mp ht j) (by positivity)
  rw [reduce_add,reduce_nsmul,ZMod.natCast_self,zero_smul,add_zero]

def extendByZero (K : Set (ι → ℝ)) (x : ℝ) (A : (ι → ℤ) → ℂ) (p : ι → ℤ) :=
  if p ∈ points K x then A p else 0

theorem box_sum (K : Set (ι → ℝ)) (x : ℝ) (hq : 0 < q) (p : ι → ℤ) (N : ℕ)
    (A : (ι → ℤ) → ℂ) :
    ∑ n ∈ box K x q p (q*N), A n =
      ∑ t ∈ zbox ι N, extendByZero K x A (p+q • t) := by
  rw [box_eq K x hq p N,sum_filter,sum_image (grid_inj p hq).injOn]
  rfl

end Directions

end
end AffineElliott
end
