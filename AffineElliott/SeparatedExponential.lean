module

public import AffineElliott.SeparatedMoments
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # An exponential moment comparison for fixed separated sites -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {D : ℕ} {X : ℕ → ℝ} {V : ℕ → ℕ → ℂ}
    {ι : Type} [Fintype ι] {v : ι → ℕ}

theorem expandRealPart (c z : ℂ) :
    ((c*z).re:ℂ) = ∑ b : Bool, (conjChoice b c / 2) * conjChoice b z := by
  rw [Fintype.sum_bool, Complex.re_eq_add_conj, map_mul]
  simp only [conjChoice_false, conjChoice_true]
  ring

theorem negligible_of_cast {u : ℕ → ℝ} (h : negligible X (fun i => (u i:ℂ))) :
    negligible X u := by
  intro ε hε
  simpa only [Complex.norm_real] using h ε hε

theorem SeparatedMoments.real [Nonempty ι] (hX : Tendsto X atTop atTop)
    (h : SeparatedMoments D X V) (hv : ShiftGap D v) (c : ι → ℂ) :
    negligible X fun i => ∑ x ∈ closedDyad (X i), ∏ j, (c j * V i (x+v j)).re := by
  let A := fun (e : ι → Bool) => ∏ j, conjChoice (e j) (c j) / 2
  have he := negligible_sum hX univ (fun (e : ι → Bool) i =>
    A e * ∑ x ∈ closedDyad (X i), shiftWord v e (V i) x)
    (fun e _ => (h ι v hv e).scale (A e))
  apply negligible_of_cast
  apply he.congr
  refine Eventually.of_forall fun i => ?_
  simp only [Complex.ofReal_sum, Complex.ofReal_prod, expandRealPart, Fintype.prod_sum]
  rw [sum_comm (s := closedDyad (X i))]
  refine sum_congr rfl fun e _ => ?_
  simp only [A, shiftWord, prod_mul_distrib, mul_sum]

omit [Fintype ι] in
theorem SeparatedMoments.subproduct (hX : Tendsto X atTop atTop)
    (h : SeparatedMoments D X V) (hv : ShiftGap D v) (c : ι → ℂ)
    (S : Finset ι) (hS : S.Nonempty) :
    negligible X fun i => ∑ x ∈ closedDyad (X i), ∏ j ∈ S, (c j * V i (x+v j)).re := by
  have : Nonempty S := hS.to_subtype
  have hh : ShiftGap D (fun j : S => v j.val) :=
    fun i j hij => hv i.val j.val fun e => hij (Subtype.ext e)
  intro ε hε
  filter_upwards [h.real hX hh (fun j : S => c j.val) ε hε] with i hi
  refine le_trans (le_of_eq (congrArg Norm.norm ?_)) hi
  exact sum_congr rfl fun x _ =>
    (prod_finset_coe (fun j => (c j * V i (x+v j)).re) S).symm

def expMajor (t : ℝ) (z : ℂ) := cosh t + z.re * sinh t

theorem expMajor_bound {z : ℂ} (hz : ‖z‖ ≤ 1) (t : ℝ) :
    exp (z.re*t) ≤ expMajor t z :=
  Real.exp_mul_le_cosh_add_mul_sinh ((Complex.abs_re_le_norm z).trans hz) t

theorem expMajor_prod_expand (t : ℝ) (z : ι → ℂ) :
    (∏ j, expMajor t (z j)) - cosh t ^ (Fintype.card ι) =
      ∑ S ∈ univ.powerset.erase (∅ : Finset ι),
         (sinh t ^ S.card * cosh t ^ (univ \ S).card) * ∏ j ∈ S, (z j).re := by
  have h0 : (∅ : Finset ι) ∈ univ.powerset := mem_powerset.mpr (empty_subset _)
  simp only [expMajor, add_comm (cosh t), Finset.prod_add, prod_mul_distrib, prod_const]
  rw [← add_sum_erase _ _ h0]
  simp only [prod_empty, card_empty, pow_zero, mul_one, one_mul, sdiff_empty, card_univ,
    add_sub_cancel_left]
  exact sum_congr rfl fun _ _ => by ring

theorem SeparatedMoments.major (hX : Tendsto X atTop atTop)
    (h : SeparatedMoments D X V) (hv : ShiftGap D v) (c : ι → ℂ) (t : ℝ) :
    negligible X fun i => (∑ x ∈ closedDyad (X i),
      ∏ j, expMajor t (c j * V i (x+v j))) -
        (closedDyad (X i)).card * cosh t ^ Fintype.card ι := by
  let a := fun S : Finset ι => sinh t ^ S.card * cosh t ^ (univ \ S).card
  let R := fun (S : Finset ι) i => ∑ x ∈ closedDyad (X i),
    ∏ j ∈ S, (c j * V i (x+v j)).re
  have he := negligible_sum hX (univ.powerset.erase (∅ : Finset ι)) (fun S i => a S * R S i)
    (fun S hS => negligible_mul (a S)
      (h.subproduct hX hv c S (ne_empty_iff_nonempty.mp (mem_erase.mp hS).1)) hX)
  intro ε hε
  filter_upwards [he ε hε] with i hi
  refine le_trans (le_of_eq (congrArg Norm.norm ?_)) hi
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  simp_rw [expMajor_prod_expand t (fun j => c j * V i (_+v j))]
  rw [sum_comm]
  simp only [a, R, mul_sum]

/-- The exponential bound follows directly from the convex chord on
[-1,1]. Independent auxiliary random signs are unnecessary. -/
theorem SeparatedMoments.exponential (hX : Tendsto X atTop atTop)
    (h : SeparatedMoments D X V) (hv : ShiftGap D v) (c : ι → ℂ) (t : ℝ)
    (hb : ∀ᶠ i in atTop, ∀ x j, ‖c j * V i (x+v j)‖ ≤ 1) :
    ∀ᶠ i in atTop, (∑ x ∈ closedDyad (X i), exp ((∑ j, (c j * V i (x+v j)).re) * t)) ≤
      3 * exp (Fintype.card ι * (t^2/2)) * X i := by
  let A := exp (Fintype.card ι * (t^2/2))
  have ha : 0 < A := exp_pos _
  have he : cosh t ^ Fintype.card ι ≤ A := by
    unfold A
    rw [exp_natCast_mul]
    exact pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) _
  filter_upwards [h.major hX hv c t A ha, hb, hX.eventually_ge_atTop 1] with i hi hbi hx
  refine le_trans (b := ∑ x ∈ closedDyad (X i), ∏ j, expMajor t (c j * V i (x+v j))) ?_ ?_
  · apply sum_le_sum
    intro x _
    rw [sum_mul, exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun j _ => expMajor_bound (hbi x j) t
  · have hm := mul_le_mul (closedDyad_card hx) he
      (pow_nonneg (cosh_pos _).le _) (by linarith : 0 ≤ 2*X i)
    rw [Real.norm_eq_abs] at hi
    change _ ≤ 3*A*X i
    linarith [le_abs_self _ |>.trans hi]

end
end AffineElliott
end
