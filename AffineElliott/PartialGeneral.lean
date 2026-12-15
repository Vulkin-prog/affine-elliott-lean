module

public import AffineElliott.PartialPhase
public import AffineElliott.LocalReplacement

/-! # Transfer of partial replacement from phases to disk-valued multiplicative functions -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
namespace PartialModel
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ}
    {w : ℕ → ℕ → ℂ} {I : ℕ → Finset ℕ} {α D ε δ : ℝ}
    {m : Fin k → Bool}
    {s : ℕ → Fin k → GeneralSite} {c : ℕ → Fin k → Candidate}

def general (x α : ℝ) (m : Fin k → Bool) (s : Fin k → GeneralSite) (c : Fin k → Candidate)
    (j : Fin k) := if m j then modelSite x α (s j) (c j) else (s j).value

theorem general_disk {x : ℝ} (hx : 0 < x) (hl : 1 ≤ log x) (hα : 0 < α)
    {s : Fin k → GeneralSite} (hs : ∀ j, m j = true → (s j).admissible x α)
    (c : Fin k → Candidate) (j : Fin k) (n : ℕ) :
    ‖general x α m s c j n‖ ≤ 1 := by
  unfold general
  split
  next h => exact GeneralSite.approx_disk _ hx (GeneralSite.split_le (hs j h) hα hl) _
  exact (s j).bound _

theorem general_transfer (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    (he : 2*ε < fitCost α) (hX : Tendsto X atTop atTop)
    (hy : GrowingSites X s) (hw : ∀ i, Weight M (w i))
    (hs : ∀ᶠ i in atTop, ∀ j, m j = true → (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, m j = true → (c i j).matchesSite (s i j) (X i) D ε) :
    negligible X (fun i => joint a b (fun j => (s i j).value) (w i) (closedDyad (X i)) -
      joint a b (general (X i) α m (s i) (c i)) (w i) (closedDyad (X i))) := by
  intro δ hδ
  have hd : 0 < δ/3 := by positivity
  obtain ⟨W,hW,_,hb⟩ := choose_cap k _ (formSize_pos a b) (by norm_num : (0:ℝ) < 6) hd
  obtain ⟨B,hB⟩ := phase_uniform hGRH ha (mul_pos hM (smallPeriod_pos W)) hα hu hD m hd
  have hB' := eventually_all.mpr fun j => (hy.1 j).eventually_ge_atTop B
  filter_upwards [hs,hc,hy.large W,hB',hX.eventually_ge_atTop B,
    hX.eventually (transfer_fits (D:=D) W he),((split_grows hα).comp hX).eventually_ge_atTop W,
    hX.eventually_ge_atTop (formSize a b:ℝ),(tendsto_log_atTop.comp hX).eventually_ge_atTop 1]
    with i hi hc' hcut hcut' hiB hf hz hx hl
  let N := ⌊formSize a b * X i⌋₊
  let z := splitScale (X i) α
  let v := enlargedWeight a b M W (w i) (s i)
  let U (j : Fin k) (σ : PrimeSigns (X i)) := ((s i j).realize W σ).value
  let V (j : Fin k) (σ : PrimeSigns (X i)) := if m j then
    ((s i j).realize W σ).approx (X i) z (c i j).H else U j σ
  have hx' : 0 < X i := (Nat.cast_pos.mpr (formSize_pos a b)).trans_le hx
  have hI := closedDyad_inScale hx'.le
  have hn := lin_in_scale ha hx hI
  have hR := hb (X i) hx'.le N (form_scale_floor ha hx).2
  have h₁ := joint_to_avg (G:=fun j => (s i j).value) (F:=U) (W:=W)
    ha (hw i) hM hn (s i) (fun j n _ => (s i j).bound n)
    (fun j σ n _ => ((s i j).realize W σ).bound n)
    (fun j => (s i j).total_error hW (hcut j).1 (hcut j).2 N)
  have hl' : 4 * (N:ℝ) / W ≤ 6*N/(W:ℝ) := by gcongr;norm_num
  have h₂ := joint_to_avg (G:=general (X i) α m (s i) (c i)) (F:=V) (W:=W)
    (R:=6*N/(W:ℝ)) ha (hw i) hM hn (s i) (fun j n _ => general_disk hx' hl hα hi _ j n)
    (by
      intro j σ n _
      unfold V
      split
      · exact ((s i j).realize W σ).approx_bound _ _ (c i j).phase _
      exact ((s i j).realize W σ).bound n)
    (by
      intro j
      by_cases hm : m j = true
      · simp only [general,V,ite_eq_left hm]
        exact (s i j).approx_total hW hx' hz (GeneralSite.split_le (hi j hm) hα hl)
          (hcut j).2 (c i j).phase N
      simp only [general,V,ite_eq_right hm]
      exact ((s i j).total_error hW (hcut j).1 (hcut j).2 N).trans hl')
  have h₁' := h₁.trans ((mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg _)).trans hR)
  refine (avg_transfer h₁' ?_ (h₂.trans hR)).trans_eq (by ring)
  intro σ
  exact hB (X i) hiB (fun j => (s i j).realize W (σ j)) (c i) hcut' hi
    (fun j hm => hf _ (hcut j).2 _ (hc' j hm) (σ j)) v
    (enlarged_disk (hw i) a b W (s i)) _ hI

end PartialModel

end
end AffineElliott
end
