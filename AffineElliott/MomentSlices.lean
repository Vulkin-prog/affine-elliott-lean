module

public import AffineElliott.MomentGrid

/-! # Uniform mixed moments with bounded coefficients that read only public data -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {X : ℕ → ℝ} {r : ℕ → ℕ → ℂ} {P : ℕ} {J : Finset ℕ}

/-- A disk-bounded array can be tested on a finite grid of fixed prefixes. -/
theorem residue_grid (hX : Tendsto X atTop atTop) (hr : ∀ l n, ‖r l n‖ ≤ 1)
    (hm : ∀ a < P, ∀ t : ℝ, 0 < t →
      negligible X (fun l => ∑ x ∈ Ioc 0 ⌊t*X l⌋₊ with x%P = a, r l x))
    (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in atTop, residueBound (r l) P (T * ⌊X l⌋₊) (ε * X l) := by
  let δ := ε/4
  have hδ : 0 < δ := by unfold δ; positivity
  have h : ∀ᶠ l in atTop, ∀ a ∈ range P, ∀ j ∈ range (⌊(T:ℝ)/δ⌋₊+1),
      ‖∑ x ∈ Ioc 0 ⌊(j*δ)*X l⌋₊ with x%P = a, r l x‖ ≤ δ * X l := by
    apply (eventually_all_finset _).mpr
    intro a ha
    apply (eventually_all_finset _).mpr
    intro j _
    rcases j.eq_zero_or_pos with hj|hj
    · subst j
      filter_upwards [hX.eventually_ge_atTop 0] with l hl
      simpa using mul_nonneg hδ.le hl
    exact hm a (mem_range.mp ha) (j*δ) (by positivity) δ hδ
  filter_upwards [h,hX.eventually_gt_atTop 0,hX.eventually_ge_atTop (1/δ)]
    with l hl hx hx'
  intro m hm' a ha
  obtain ⟨j,hj,he,he'⟩ := pick_grid hx hδ hm'
  refine (residue_increment (hr l) he P a).trans ?_
  have h₁ := hl a (mem_range.mpr ha) j (mem_range.mpr (Nat.lt_succ_of_le hj))
  have h₂ := (div_le_iff₀ hδ).mp hx'
  unfold δ at *
  linarith

/-- Uniformity in the two moving endpoints follows from the prefix
moments and the disk bound. -/
theorem moment_grid (hX : Tendsto X atTop atTop) (hr : ∀ l n, ‖r l n‖ ≤ 1)
    (hm : PrefixMoments X r) (hJ : J.Nonempty) (C : Finset ℕ) (hP : 0 < P)
    (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in atTop, residueBound (mixedTerm (r l) J C) P (T * ⌊X l⌋₊) (ε * X l) := by
  exact residue_grid hX (fun l => mixedTerm_bound (hr l) J C) (hm J hJ C P hP) T hε

/-- Any bounded test with a fixed period and a fixed budget of moving
cuts can multiply the mixed moment. The cuts can depend on the scale. -/
theorem moment_slices (hX : Tendsto X atTop atTop) (hr : ∀ l n, ‖r l n‖ ≤ 1)
    (hm : PrefixMoments X r) (hJ : J.Nonempty) (C : Finset ℕ) (hP : 0 < P)
    (T K : ℕ) (D : ℕ → Finset ℕ) (hD : ∀ l, #(D l) ≤ K)
    (w : ℕ → ℕ → ℂ) (hw : ∀ l x, ‖w l x‖ ≤ 1)
    (hfree : ∀ l x y, sameSlice P (D l) x y → w l x = w l y) :
    negligible X (fun l => ∑ x ∈ Ioc 0 (T * ⌊X l⌋₊), mixedTerm (r l) J C x * w l x) := by
  intro ε hε
  let c : ℝ := 2^K * P * 2
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [moment_grid hX hr hm hJ C hP T (div_pos hε hc),hX.eventually_gt_atTop 0]
    with l he hl
  refine (slice_bound hP he (hw l) (D l) (Nat.zero_le _) le_rfl
    (fun x _ y _ => hfree l x y)).trans ?_
  calc
    _ ≤ 2^K * (P * (2*(ε/c * X l))) := by
      gcongr
      · norm_num
      · exact hD l
    _ = c * (ε/c) * X l := by unfold c; ring
    _ = _ := by rw [mul_div_cancel₀ _ hc.ne']

end
end AffineElliott
end
