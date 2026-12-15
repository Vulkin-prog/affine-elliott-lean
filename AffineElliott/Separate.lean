module

public import AffineElliott.OneSlow
public import AffineElliott.Observation

/-! # Theorem 1.4, uniform product law with one arbitrarily slow cutoff -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ : ℝ}

theorem observation_sequence (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) {X : ℕ → ℝ} (hX : Tendsto X atTop atTop)
    {I : ℕ → Finset ℕ} (hI : ∀ i, InScale (X i) (I i))
    {w : ℕ → ℕ → ℂ} (hw : ∀ i, Weight M (w i)) (hα : 0 < α) (hu : α ≤ 1)
    {j : Fin k} {y : ℕ → Fin k → ℝ} (hy : Tendsto (fun i => y i j) atTop atTop)
    (hs : ∀ i l, l ≠ j → exp ((log (X i))^α) ≤ y i l)
    (hy' : ∀ i l, y i l ≤ X i) (A : ℕ → Fin k → Observation) :
    negligible X (fun i => joint a b (fun l => (A i l).value (y i l)) (w i) (I i) -
      (∑ n ∈ I i, w i n) * (∏ l, (A i l).mean (X i) (y i l))) := by
  let s (e : Fin k → Bool) (i : ℕ) (l : Fin k) := (A i l).site (y i l) (e l)
  have h (e : Fin k → Bool) := one_slow hGRH (s:=s e) (e:=e) (j:=j)
    ha hM hX hI hw hα hu
    (fun l hl => Eventually.of_forall fun i => ⟨hs i l hl,hy' i l⟩) hy
    (Eventually.of_forall fun i => hy' i j) (fun _ _ => rfl)
  apply (negligible_sum hX univ (fun e i =>
    joint a b (fun l => (s e i l).value) (w i) (I i) -
      (∑ n ∈ I i, w i n) * (∏ l, (s e i l).parityMean (e l) (X i))) (fun e _ => h e)).congr
  refine Eventually.of_forall fun i => ?_
  rw [sum_sub_distrib,← mul_sum,expand_observations,expand_means]

theorem observation_uniform (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ j : Fin k, ∀ X : ℝ, Y ≤ X → ∀ y : Fin k → ℝ, Y ≤ y j →
      (∀ l, l ≠ j → exp ((log X)^α) ≤ y l) → (∀ l, y l ≤ X) →
      ∀ (A : Fin k → Observation) (w : ℕ → ℂ), Weight M w → ∀ I : Finset ℕ, InScale X I →
      ‖joint a b (fun l => (A l).value (y l)) w I -
        (∑ n ∈ I, w n) * (∏ l, (A l).mean X (y l))‖ ≤ δ*X := by
  apply eventually_all.mpr
  intro j
  by_contra h
  have bad (i : ℕ) : ∃ X : ℝ, i ≤ X ∧ ∃ y : Fin k → ℝ, i ≤ y j ∧
      (∀ l, l ≠ j → exp ((log X)^α) ≤ y l) ∧ (∀ l, y l ≤ X) ∧
      ∃ (A : Fin k → Observation) (w : ℕ → ℂ), Weight M w ∧
      ∃ I : Finset ℕ, InScale X I ∧ δ*X <
      ‖joint a b (fun l => (A l).value (y l)) w I - (∑ n ∈ I, w n) * (∏ l, (A l).mean X (y l))‖ := by
    by_contra! he
    apply h
    filter_upwards [eventually_ge_atTop (i:ℝ)] with Y hi X hx y hy
    exact he X (hi.trans hx) y (hi.trans hy)
  choose X hX y hy hs hy' A w hw I hI he using bad
  have ht := tendsto_atTop_mono hX tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun i => y i j) atTop atTop :=
    tendsto_atTop_mono hy tendsto_natCast_atTop_atTop
  obtain ⟨i,hi⟩ := (observation_sequence hGRH ha hM ht hI hw hα hu ht' hs hy' A δ hδ).exists
  exact (he i).not_ge hi

/-- Equation (rough). A common lower bound Y on X and a single exceptional
cutoff suffices. All parameters following Y can vary, even the exceptional
index and the tests. The cycle over 0,...,M-1 equals that over 1,...,M. -/
theorem separate_observations (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ j : Fin k, ∀ X : ℝ, Y ≤ X → ∀ y : Fin k → ℝ, Y ≤ y j →
      (∀ l, l ≠ j → exp ((log X)^α) ≤ y l) → (∀ l, y l ≤ X) →
      ∀ (A : Fin k → Observation) (w : ℕ → ℂ), Weight M w →
      ∀ u v : ℝ, X ≤ u → u ≤ v → v ≤ 2*X → ∀ I : Finset ℕ, IntervalPoints u v I →
      ‖joint a b (fun l => (A l).value (y l)) w I / (X:ℂ) -
        ((v-u:ℝ):ℂ) / X * cycle M w * (∏ l, (A l).mean X (y l))‖ ≤ δ := by
  filter_upwards [observation_uniform hGRH ha hM hα hu (half_pos hδ),
    eventually_gt_atTop 0,eventually_ge_atTop ((4*M+2)/(δ/2))]
    with Y h hp hY j X hx y hy hs hy' A w hw u v hl huv hr I hi
  have hx' := hp.trans_le hx
  have h₁ := h j X hx y hy hs hy' A w hw I (hi.inScale hl hr)
  have h₂ := periodic_window hM hw hx'.le hl hr huv hi
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← sub_div,norm_div,Complex.norm_real,
    Real.norm_of_nonneg hx'.le,div_le_iff₀ hx']
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ ?_).trans
    (show δ/2*X + (4*M+2) ≤ δ*X by linarith [(div_le_iff₀ (half_pos hδ)).mp (hY.trans hx)]))
  rw [← sub_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (by
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => Observation.mean_bound _ _ _)).trans h₂

end
end AffineElliott
end
