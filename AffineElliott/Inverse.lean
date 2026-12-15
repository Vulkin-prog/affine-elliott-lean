module

public import AffineElliott.PhaseInverse
public import AffineElliott.LargeRealization
public import AffineElliott.Elliott

/-! # The simultaneous inverse theorem and the corrected Elliott conjecture -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α : ℝ}

/-- Theorem 1.1, with the functions, cofactor tests, weight, interval and
cutoffs all free to vary with X. Apply height_bound for the last assertion. -/
theorem inverse_at (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) : InverseAt a b M α := by
  intro δ hδ
  obtain ⟨W,_,C,hC,h⟩ := large_realization ha hM hα hδ
  obtain ⟨K,hK,hp⟩ := phase_inverse hGRH ha (mul_pos hM (smallPeriod_pos W)) hα hu _ (half_pos hδ)
  have he : K ≤ 2*C + 2*K := by linarith
  refine ⟨2*C+2*K,hK.trans he,?_⟩
  filter_upwards [h,hp,eventually_ge_atTop 0] with X hr hi hx I hI f B hf hB w hw y hy hl
  let s : Fin k → GeneralSite := fun j => ⟨y j,f j,B j,hf j,hB j⟩
  obtain ⟨r,hc⟩ := hr s hy w hw I hI hl
  obtain ⟨t,ht,hd⟩ := hi r
  refine ⟨t,ht.enlarge hx he,fun j => ?_⟩
  obtain ⟨q,hq,hlq,χ,hχ,hd'⟩ := hd j
  change distSq (r.site j).f (twist χ (t j)) (r.site j).cutoff ≤ K at hd'
  rw [(hc j).1] at hd'
  refine ⟨q,hq,hlq.trans he,χ,hχ,?_⟩
  exact (disk_triangle (hf j) (r.site j).phase.1 (twist_disk χ (t j)) (y j)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hc j).2 (by norm_num))
      (mul_le_mul_of_nonneg_left hd' (by norm_num)))

theorem simultaneous_inverse (hGRH : DirichletLNonvanishingRightOfHalf) :
    SimultaneousInverse := by
  exact fun _ _ _ ha _ hM _ hα hu => inverse_at hGRH ha hM hα hu

/-- Corollary 1.2, extended to arbitrary periodic weights. -/
theorem varying_functions (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      ∀ᶠ X : ℝ in atTop, ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ),
        (∀ j, MultiplicativeDisk (f j)) → Weight M w →
        (∃ j, Far (f j) A (A*X^(k-1))) →
        ‖partialSum (entry a b f w) ⌊X⌋₊‖ ≤ η*X := by
  exact varying_real ha (inverse_at hGRH ha hM one_pos le_rfl) hη

/-- The corrected Elliott conjecture for ordinary means. -/
theorem elliott_ordinary (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M)
    {j : Fin k} {g : ℕ → ℂ} (hs : Strong g)
    (f : ℝ → Fin k → ℕ → ℂ) (w : ℝ → ℕ → ℂ)
    (hf : ∀ X, ∀ i, MultiplicativeDisk (f X i)) (hw : ∀ X, Weight M (w X))
    (he : ∀ X, f X j = g) :
    Tendsto (fun X : ℝ => partialSum (entry a b (f X) (w X)) ⌊X⌋₊ / (X:ℂ)) atTop (𝓝 0) := by
  exact corrected_ordinary ha (inverse_at hGRH ha hM one_pos le_rfl) hs f w hf hw he

/-- The corrected Elliott conjecture for logarithmic means on arbitrary
windows of divergent harmonic mass. The other sites may depend on the window. -/
theorem elliott_log (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M)
    {j : Fin k} {g : ℕ → ℂ} (hs : Strong g)
    {ι : Type} {l : Filter ι} {U V : ι → ℝ} (huv : ∀ᶠ i in l, U i ≤ V i)
    (hm : Tendsto (fun i => mass ⌊U i⌋₊ ⌊V i⌋₊) l atTop)
    (f : ι → Fin k → ℕ → ℂ) (w : ι → ℕ → ℂ)
    (hf : ∀ i j, MultiplicativeDisk (f i j)) (hw : ∀ i, Weight M (w i))
    (hj : ∀ i, f i j = g) :
    Tendsto (fun i => logMean (entry a b (f i) (w i)) (U i) (V i)) l (𝓝 0) := by
  exact corrected_log ha (inverse_at hGRH ha hM one_pos le_rfl) hs huv hm f w hf hw hj

end
end AffineElliott
end
