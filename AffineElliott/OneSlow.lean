module

public import AffineElliott.SlowClasses
public import AffineElliott.FastParity

/-! # The product estimate with one unrestricted growing cutoff -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ}
    {w : ℕ → ℕ → ℂ} {I : ℕ → Finset ℕ} {α : ℝ}
    {s : ℕ → Fin k → PhaseSite} {e : Fin k → Bool} {j : Fin k}

def keepOne (j : Fin k) (s : Fin k → PhaseSite) (e : Fin k → Bool) (x : ℝ) (l : Fin k) :=
  if l = j then (s l).value else (s l).predict (e l) x

theorem replace_fast (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hX : Tendsto X atTop atTop)
    (hI : ∀ i, InScale (X i) (I i)) (hw : ∀ i, Weight M (w i))
    (hα : 0 < α) (hu : α ≤ 1)
    (hs : ∀ l, l ≠ j → ∀ᶠ i in atTop, (s i l).admissible (X i) α)
    (hy : Tendsto (fun i => (s i j).cutoff) atTop atTop)
    (hf : ∀ l i, (s i l).f = parityPhase (e l)) :
    negligible X (fun i => joint a b (fun l => (s i l).value) (w i) (I i) -
      joint a b (keepOne j (s i) e (X i)) (w i) (I i)) := by
  have hd (l : Fin k) : FixedDilations (fun i => (s i l).value) (fun i => (s i l).f) := by
    by_cases h : l = j
    · subst l
      exact value_fixed (s:=fun i => s i j) hy
    exact PhaseSite.fixed (s:=fun i => s i l) hX hα (hs l h)
  apply negligible_of_tendsto hX
  refine replace_sites ha hM hX hI hw (F:=fun i l => (s i l).value)
    (G:=fun i => keepOne j (s i) e (X i)) (ω:=fun i l => (s i l).f)
    (fun i l => (s i l).bound) ?_ hd ?_ ?_
  · intro i l n
    unfold keepOne
    split
    · exact (s i l).bound _
    exact (s i l).predict_bound _ _ _
  · intro l
    by_cases h : l = j
    · simpa only [keepOne,ite_eq_left h] using hd l
    simp only [keepOne,ite_eq_right h]
    exact predict_fixed (s:=fun i => s i l) (hf l)
  intro l
  by_cases h : l = j
  · simpa only [keepOne,ite_eq_left h,sub_self,zero_div] using prefix_zero hX
  simp only [keepOne,ite_eq_right h]
  exact fast_noise hGRH (s:=fun i => s i l) hX hα hu (hs l h) (hf l)

theorem keep_sum (s : Fin k → PhaseSite) (e : Fin k → Bool) (x : ℝ) (j : Fin k)
    (w : ℕ → ℂ) {I : Finset ℕ} (hp : ∀ l, ∀ n ∈ I, 0 < lin (a l) (b l) n) :
    joint a b (keepOne j s e x) w I - (∑ n ∈ I, w n) * (∏ l, (s l).parityMean (e l) x) =
      2 * (∏ l ∈ univ.erase j, (s l).parityMean (e l) x) *
        ∑ n ∈ I, w n * (s j).noise (e j) x (lin (a j) (b j) n) := by
  rw [joint,sum_mul,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have h : ∏ l ∈ univ.erase j, keepOne j s e x l (lin (a l) (b l) n) =
      ∏ l ∈ univ.erase j, (s l).parityMean (e l) x := by
    exact prod_congr rfl fun l hl => by rw [keepOne,ite_eq_right (mem_erase.mp hl).1,
      PhaseSite.predict,positivePart,ite_eq_right (hp l n hn).ne']
  rw [← prod_erase_mul _ _ (mem_univ j),h,
    ← prod_erase_mul univ (fun l => (s l).parityMean (e l) x) (mem_univ j),
    keepOne,ite_eq_left rfl,PhaseSite.noise,PhaseSite.predict,positivePart,
    ite_eq_right (hp j n hn).ne']
  ring

theorem parity_mean_product (s : Fin k → PhaseSite) (e : Fin k → Bool) (x : ℝ)
    (J : Finset (Fin k)) : ‖∏ l ∈ J, (s l).parityMean (e l) x‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => PhaseSite.parity_bound _ _ _

theorem one_slow (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hX : Tendsto X atTop atTop)
    (hI : ∀ i, InScale (X i) (I i)) (hw : ∀ i, Weight M (w i))
    (hα : 0 < α) (hu : α ≤ 1)
    (hs : ∀ l, l ≠ j → ∀ᶠ i in atTop, (s i l).admissible (X i) α)
    (hy : Tendsto (fun i => (s i j).cutoff) atTop atTop)
    (hy' : ∀ᶠ i in atTop, (s i j).cutoff ≤ X i)
    (hf : ∀ l i, (s i l).f = parityPhase (e l)) :
    negligible X (fun i => joint a b (fun l => (s i l).value) (w i) (I i) -
      (∑ n ∈ I i, w i n) * (∏ l, (s i l).parityMean (e l) (X i))) := by
  have h₁ := replace_fast hGRH ha hM hX hI hw hα hu hs hy hf
  have h₂ := slow_classes hGRH (s:=fun i => s i j) hX hy hy' (hf j)
  have h₃ := h₂.affine hX (fun i => (s i j).noise_bound _ _) (ha.2.1 j) (b j) hM hw hI
  have h₄ := h₃.mul_bound (G:=fun i => 2 * ∏ l ∈ univ.erase j, (s i l).parityMean (e l) (X i))
    (K:=2) (Eventually.of_forall fun i => by
      rw [norm_mul,Complex.norm_ofNat]
      exact mul_le_of_le_one_right (by norm_num) (parity_mean_product _ _ _ _))
  have hp : ∀ᶠ i in atTop, ∀ l, ∀ n ∈ I i, 0 < lin (a l) (b l) n :=
    eventually_all.mpr fun l => scale_positive hX hI (ha.2.1 l) (b l)
  apply (negligible_add h₁ h₄).congr
  filter_upwards [hp] with i hi
  rw [← keep_sum _ _ _ _ _ hi,sub_add_sub_cancel]

end
end AffineElliott
end
