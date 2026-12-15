/- Modified for complex arrays and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.Law.Rounding
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Replacing a product of real letters by a product of exterior predictions

At each step the factors still awaiting replacement are distinct from the
tested site. The already replaced factors omit it by the difference-set
condition. This lets us use a single residual test per factor.
-/

@[expose] public section
open Finset
noncomputable section
namespace Chowla.Law

variable {u : Cut} {b : ℕ} {f g : Obs} {t : ℝ}

/-- Omitting all differences suffices for each shifted observation to omit
every tested site. -/
theorem Exterior.shift_of_differences {s : Finset ℕ}
    (hf : Exterior ((s ×ˢ s).image (fun p => (p.1 : ℚ) - p.2)) f) :
    ∀ a ∈ s, ∀ i ∈ s, Exterior {↑a} (fun X n => f X (n+i)) := by
  intro a ha i hi
  apply (hf.shift i).mono
  refine singleton_subset_iff.mpr (mem_image.mpr ⟨(a : ℚ) - i, ?_, sub_add_cancel _ _⟩)
  exact mem_image.mpr ⟨(a, i), mem_product.mpr ⟨ha, hi⟩, rfl⟩

theorem UnitBound.prod_shifts (hf : UnitBound f) (s : Finset ℕ) :
    UnitBound (fun X n => ∏ i ∈ s, f X (n+i)) := by
  intro X n
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hf X _)

private theorem unit_mul (hf : UnitBound f) (hg : UnitBound g) :
    UnitBound (fun X n => f X n * g X n) := by
  intro X n
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hg X n)).trans (hf X n)

/-- The unquantized real letters outside the predicted site can be used as
test factors. The exterior weight is approximated uniformly by finite queries. -/
theorem Fit.test_with_product (hf : Fit u b f (t^2)) (ht : 0 < t) (a : ℕ) (s : Finset ℕ)
    (ha : a ∉ s) (hg : UnitBound g) (hG : Exterior {↑a} g) :
    |I u b (fun X n => (u.y X (n+a) - f X (n+a)) * ((∏ i ∈ s, u.y X (n+i)) * g X n))| ≤
    t * (b + 1) / 2 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ : ℝ := ε/(2*(b:ℝ)*s.card+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨q,hq,hqu,hqe⟩ := u.rounded hδ
  let W : Obs := fun X n => (∏ i ∈ s, q X (n+i)) * g X n
  have hW : UnitBound W := unit_mul (hqu.prod_shifts s) hg
  have hWE : Exterior {↑a} W := by
    apply Exterior.mul _ hG
    refine Exterior.prod s (F := fun i X n => q X (n+i)) ?_
    intro i hi
    have hia : i ≠ a := by rintro rfl; exact ha hi
    exact Exterior.signNat hq i (by simp [hia])
  let R : Obs := fun X n => u.y X (n+a) - f X (n+a)
  have hR : Bdd R := (u.bdd_y.comp (· + a)).sub (hf.bound.bdd.comp (· + a))
  have hU := unit_mul (u.unit_y.prod_shifts s) hg
  have h := hf.unit_test a hWE hW ht
  refine le_trans (b := _ + |I u b (fun X n => R X n * ((∏ i ∈ s, u.y X (n+i)) * g X n))
      - I u b (fun X n => R X n * W X n)|) ?_ (add_le_add h ?_)
  · rw [add_comm]
    exact sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)
  rw [← I_sub u b (hR.mul hU.bdd) (hR.mul hW.bdd)]
  refine (I_abs_bound u b (C := 2 * (s.card * δ)) ?_).trans ?_
  · intro X n
    dsimp only [W]
    rw [← mul_sub,← sub_mul,abs_mul,abs_mul]
    have h₂ : |R X n| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add (u.unit X _) (hf.bound X _)).trans (by norm_num))
    exact mul_le_mul h₂ ((mul_le_of_le_one_right (abs_nonneg _) (hg X n)).trans
      (prod_approx (s := s) (x := fun i => u.y X (n+i)) (y := fun i => q X (n+i))
        (fun _ => u.unit _ _) (fun _ => hqu _ _) (fun _ => hqe _ _))) (by positivity) (by norm_num)
  · have hδ' : δ * (2*(b:ℝ)*s.card+1) = ε := div_mul_cancel₀ ε (by positivity)
    linarith only [hδ',hδ]

/-- The weight records earlier replacements and omits all sites still to be tested. -/
theorem Fit.weighted_products (hf : Fit u b f (t^2)) (ht : 0 < t) (s : Finset ℕ)
    (hE : ∀ a ∈ s, ∀ i ∈ s, Exterior {↑a} (fun X n => f X (n+i)))
    (hg : UnitBound g) (hG : ∀ a ∈ s, Exterior {↑a} g) :
    |I u b (fun X n => ((∏ a ∈ s, u.y X (n+a)) - (∏ a ∈ s, f X (n+a))) * g X n)| ≤
      s.card * (t * (b + 1) / 2) := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert a s ha ih =>
    let W : Obs := fun X n => (∏ i ∈ s, u.y X (n+i)) * g X n
    let G : Obs := fun X n => f X (n+a) * g X n
    have hW : UnitBound W := unit_mul (u.unit_y.prod_shifts s) hg
    have hG' : UnitBound G := unit_mul (f := fun X n => f X (n+a)) (fun X _ => hf.bound X _) hg
    have hGE : ∀ i ∈ s, Exterior {↑i} G := fun i hi =>
      (hE i (mem_insert_of_mem hi) a (mem_insert_self ..)).mul (hG i (mem_insert_of_mem hi))
    have hsub := ih (fun i hi j hj => hE i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)) hG' hGE
    have h₁ := ((u.bdd_y.comp (· + a)).sub (hf.bound.bdd.comp (· + a))).mul hW.bdd
    have h₂ := ((u.unit_y.prod_shifts s).bdd.sub (hf.bound.prod_shifts s).bdd).mul hG'.bdd
    have he :
        (fun X n => ((∏ i ∈ insert a s, u.y X (n+i)) - (∏ i ∈ insert a s, f X (n+i))) * g X n) =
        (fun X n => (u.y X (n+a) - f X (n+a)) * W X n +
          ((∏ i ∈ s, u.y X (n+i)) - (∏ i ∈ s, f X (n+i))) * G X n) := by
      funext X n
      simp only [prod_insert ha, W, G]
      ring
    rw [he, I_add u b h₁ h₂, card_insert_of_notMem ha, Nat.cast_succ, add_mul, one_mul, add_comm
      ((s.card : ℝ) * _)]
    exact (abs_add_le _ _).trans (add_le_add (hf.test_with_product ht a s ha hg (hG a (mem_insert_self ..))) hsub)

/-- The product replacement error is at most the sum of the single-site errors. -/
theorem Fit.products (hf : Fit u b f (t^2)) (ht : 0 < t) (s : Finset ℕ)
    (hE : ∀ a ∈ s, ∀ i ∈ s, Exterior {↑a} (fun X n => f X (n+i))) :
    |I u b (fun X n => ∏ a ∈ s, u.y X (n+a)) - I u b (fun X n => ∏ a ∈ s, f X (n+a))| ≤
      s.card * (t * (b + 1) / 2) := by
  rw [← I_sub u b (u.unit_y.prod_shifts s).bdd (hf.bound.prod_shifts s).bdd]
  simpa only [mul_one] using hf.weighted_products ht s hE (g := fun _ _ => 1)
    (fun _ _ => by simp) (fun _ _ => Exterior.const 1)

end Chowla.Law
