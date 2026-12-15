module

public import AffineElliott.FreezeSite

/-! # Theorem 6.2 for the difference between an affine product and its model -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M D : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {X : ℕ → ℝ} {w : ℕ → ℕ → ℂ} {α A ε : ℝ} {s : ℕ → Fin k → GeneralSite}
    {c : ℕ → Fin k → Candidate}

def modelSite (Y α : ℝ) (s : GeneralSite) (c : Candidate) :=
  s.approx Y (splitScale Y α) c.H

def markedRow (a : Fin k → ℕ) (b : Fin k → ℤ)
    (s : Fin k → GeneralSite) (w : ℕ → ℂ) :=
  siteRow a b (fun j => (s j).value) w

def modelRow (a : Fin k → ℕ) (b : Fin k → ℤ) (Y α : ℝ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) :=
  siteRow a b (fun j => modelSite Y α (s j) (c j)) w

theorem markedRow_bound {s : Fin k → GeneralSite} {w : ℕ → ℂ} (hw : Weight M w)
    (a : Fin k → ℕ) (b : Fin k → ℤ) (n : ℕ) : ‖markedRow a b s w n‖ ≤ 1 :=
  siteRow_bound a b (fun j => (s j).bound) hw n

theorem modelRow_bound {s : Fin k → GeneralSite} {w : ℕ → ℂ} {Y : ℝ}
    (hw : Weight M w) (hY : 0 < Y) (hα : 0 < α) (hl : 1 ≤ log Y)
    (hs : ∀ j, (s j).admissible Y α) (c : Fin k → Candidate)
    (a : Fin k → ℕ) (b : Fin k → ℤ) (n : ℕ) : ‖modelRow a b Y α s c w n‖ ≤ 1 :=
  siteRow_bound a b (fun j => GeneralSite.approx_disk (c j) hY
    (GeneralSite.split_le (hs j) hα hl)) hw n

theorem replacement_switch_rule (hGRH : DirichletLNonvanishingRightOfHalf)
    (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hA : 1 ≤ A) (he : 2*ε < fitCost α)
    (hX : Tendsto X atTop atTop)
    (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A ε) :
    SwitchRule X M (fun i j => (s i j).value)
      (fun i j => modelSite (X i) α (s i j) (c i j)) := by
  intro t a b ha j e r w hw
  let z := fun i => splitScale (X i) α
  let U := fun i l => (s i (j l)).variant (z i) (c i (j l)) (e l) (r l)
  let T := fun i l => (c i (j l)).choose (e l)
  let P := fun i l => (s i (j l)).prefactor (X i) (z i) (c i (j l)) (e l) (r l)
  have hh : negligible X fun i =>
      joint a b (fun l => (U i l).value) (w i) (closedDyad (X i)) -
      joint a b (fun l => modelSite (X i) α (U i l) (T i l)) (w i) (closedDyad (X i)) := by
    intro δ hδ
    filter_upwards [hX.eventually (general_replacement hGRH ha hM hα hu hA he hδ),
      hs, hc, hX.eventually_ge_atTop 0] with i hr hi hc' hx
    apply hr (U i) (T i) _ (fun l => (hc' (j l)).variant (z i) (e l) (r l))
      (w i) (hw i) _ (closedDyad_inScale hx)
    intro l
    simpa only [U, GeneralSite.admissible, GeneralSite.variant_eq] using hi (j l)
  apply joint_scaled_switch ha hX hw (c:=P) (r:=r) hh
  filter_upwards [hs,hX.eventually_gt_atTop 0,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1]
    with i hi hx hl l
  have hz := GeneralSite.split_le (hi (j l)) hα hl
  refine ⟨GeneralSite.prefactor_bound _ _ _ hx hz, fun n hn => ?_⟩
  have h := GeneralSite.variant_scale (c i (j l)) (e l) (r l) (X i) hz hn
  refine ⟨?_,?_,h.2⟩
  · simp only [switched,ite_apply]
    exact h.1
  · rw [chosen, conjChoice_norm]
    exact GeneralSite.approx_disk _ hx hz n

theorem replacement_separated (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hA : 1 ≤ A) (he : 2*ε < fitCost α)
    (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i))
    (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A ε)
    (hgap : FormGap a b D) :
    SeparatedMoments D X (fun i n => markedRow a b (s i) (w i) n -
      modelRow a b (X i) α (s i) (c i) (w i) n) :=
  (replacement_switch_rule hGRH hM hα hu hA he hX hs hc).separated ha hgap hX hw

/-- Theorem 6.2, first array. The candidate cutoff in the paper is
fitCost α / 4. This allows any fixed coefficient below fitCost α / 2. -/
theorem local_replacement (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hA : 1 ≤ A) (he : 2*ε < fitCost α)
    (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i))
    (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A ε)
    {H : ℕ → ℕ} (hH : Tendsto H atTop atTop) (C : ℝ) (W : WordFamily) (d : ℕ) :
    Tendsto (fun i => maxTotal (X i) (H i) C
      (localTest W (d+1) (fun n => markedRow a b (s i) (w i) n -
        modelRow a b (X i) α (s i) (c i) (w i) n)) / X i) atTop (𝓝 0) := by
  apply local_of_separated hX hH C W d (Nat.succ_pos _) _
    (replacement_separated hGRH ha hM hα hu hA he hX hw hs hc (formGap_spec a b))
  filter_upwards [hs,hX.eventually_gt_atTop 0,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1]
    with i hi hx hl n
  exact (norm_sub_le _ _).trans ((add_le_add (markedRow_bound (hw i) a b n)
    (modelRow_bound (hw i) hx hα hl hi (c i) a b n)).trans_eq (by norm_num))

end
end AffineElliott
end
