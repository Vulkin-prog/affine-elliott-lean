module

public import AffineElliott.PatchLoss
public import AffineElliott.RegionWeight
public import AffineElliott.ParallelClasses

/-! # Joint finite quotients for all arithmetic directions -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open MeasureTheory
variable {ι G : Type} [Fintype ι] [Fintype G] {K : Set (ι → ℝ)} {u : G → ι → ℤ}
    {M q : ℕ} {x z : ℝ} {X : ℕ → ℝ} {w : (ι → ZMod M) → ℂ} {φ : (ι → ℝ) → ℂ}
    {L : G → Parallel} {s : SiteData L} {e : FitData L} {f : G → ℕ → ℂ}

def sample (K : Set (ι → ℝ)) (u : G → ι → ℤ) (w : (ι → ZMod M) → ℂ)
    (φ : (ι → ℝ) → ℂ) (f : G → ℕ → ℂ) (x : ℝ) :=
  latticeMean x (fun n => weigh K x w φ n * lines u f n)

def onQuotient (h : M ∣ q) (u : G → ι → ℤ) (w : (ι → ZMod M) → ℂ)
    (f : G → ℕ → ℂ) (r : ι → ZMod q) :=
  w (project h r) * ∏ j, f j (reduce q (u j) ⬝ᵥ r).val

theorem dot_pos {u : ι → ℤ} (h : Positive K u) {p : ι → ℤ}
    (hx : 0 < x) (hp : scaled x p ∈ K) : 0 < u ⬝ᵥ p := by
  have he := h _ hp
  rw [form_scaled,lt_div_iff₀ hx,zero_mul] at he
  exact_mod_cast he

theorem quotient_identity (h : M ∣ q) (hu : ∀ j, Positive K (u j))
    (hf : ∀ j, Weight q (f j)) (hx : 0 < x) (w : (ι → ZMod M) → ℂ) (φ : (ι → ℝ) → ℂ) :
    sample K u w φ f x = latticeMean x (weigh K x (onQuotient h u w f) φ) := by
  apply latticeMean_congr
  intro p
  by_cases hp : scaled x p ∈ K
  · have he (j) : f j (reduce q (u j) ⬝ᵥ reduce q p).val = f j (u j ⬝ᵥ p).toNat := by
      have h₁ : (((u j ⬝ᵥ p).toNat:ℕ) : ZMod q) = ((u j ⬝ᵥ p:ℤ):ZMod q) := by
        rw [← Int.cast_natCast,Int.toNat_of_nonneg (dot_pos (hu j) hx hp).le]
      rw [reduce_dot,← h₁,ZMod.val_natCast,periodic_mod (hf j).1]
    simp only [weigh,mask,hp,ite_true,onQuotient,project_reduce,he,lines]
    ring
  simp [weigh,mask,hp]

theorem quotient_limit [NeZero q] (h : M ∣ q) (hK : Geometry K u)
    (hw : ∀ r, ‖w r‖ ≤ 1) (hφ : Regular K φ) (hf : ∀ j, Weight q (f j))
    (hX : Tendsto X atTop atTop) :
    Tendsto (fun i => sample K u w φ f (X i)) atTop
      (𝓝 ((∫ z in K, φ z) * residueAverage q (onQuotient h u w f))) := by
  have hd (r) : ‖onQuotient h u w f r‖ ≤ 1 := by
    rw [onQuotient,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw _)).trans (prod_unit_bound fun j _ =>
      (hf j).2 _)
  apply (periodic_limit hK.body hX hd hφ).congr'
  exact (hX.eventually_gt_atTop 0).mono fun _ hi => (quotient_identity h hK.positive hf hi w φ).symm

def arith (L : G → Parallel) (s : SiteData L) (e : FitData L) (z : ℝ) :=
  fun j => finiteRow (L j).a (L j).b z (s j) (e j)

def capped (L : G → Parallel) (s : SiteData L) (e : FitData L) (z : ℝ) (d : ℕ) :=
  fun j => capRow (L j).a (L j).b 1 ⌊z⌋₊ d (s j) (e j) (fun _ => 1)

def Within (L : G → Parallel) (e : FitData L) (z : ℝ) :=
  0 ≤ z ∧ ∀ j r, ((e j r).q:ℝ) ≤ z

omit [Fintype G] in
theorem arith_disk (L : G → Parallel) (s : SiteData L) (e : FitData L) (z : ℝ) (j n) :
    ‖arith L s e z j n‖ ≤ 1 := arithmeticRow_bound (weight_one 1) ..

omit [Fintype G] in
theorem capped_weight (h : Within L e z) (s : SiteData L) (M d : ℕ) (j : G) :
    Weight (M * capModulus 1 ⌊z⌋₊ d) (capped L s e z d j) :=
  (capRow_weight _ _ d (weight_one 1) (fun l => Nat.le_floor (h.2 j l))).enlarge
    (dvd_mul_left (capModulus 1 ⌊z⌋₊ d) M)

def jointResidue [NeZero M] (L : G → Parallel) (u : G → ι → ℤ)
    (s : SiteData L) (e : FitData L) (z : ℝ) (w : (ι → ZMod M) → ℂ) (d : ℕ) :=
  let R := capModulus 1 ⌊z⌋₊ d
  let _ : NeZero (M*R) := ⟨(Nat.mul_pos (NeZero.pos M) (capModulus_pos one_pos _ _)).ne'⟩
  residueAverage (M*R) (onQuotient (dvd_mul_right M R) u w (capped L s e z d))

/-- The joint Haar average in the finite-quotient convention. -/
def jointHaar [NeZero M] (L : G → Parallel) (u : G → ι → ℤ)
    (s : SiteData L) (e : FitData L) (z : ℝ) (w : (ι → ZMod M) → ℂ) :=
  limUnder atTop (jointResidue L u s e z w)

end Directions

end
end AffineElliott
end
