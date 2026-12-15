module

public import AffineElliott.GeneralFits
public import AffineElliott.SpliceAverage

/-! # Discrete model replacement for general multiplicative inputs -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α D ε δ : ℝ}

theorem avg_transfer {ι : Type*} [Fintype ι] [Nonempty ι] {f g : ι → ℂ} {x y : ℂ} {L : ℝ}
    (h₁ : ‖x - finiteAvg f‖ ≤ L) (h₂ : ∀ i, ‖f i - g i‖ ≤ L)
    (h₃ : ‖y - finiteAvg g‖ ≤ L) : ‖x-y‖ ≤ 3*L := by
  have he : ‖finiteAvg f - finiteAvg g‖ ≤ L := by
    rw [← finiteAvg_sub]
    exact finiteAvg_bound h₂
  rw [norm_sub_rev] at h₃
  apply (norm_sub_le_norm_sub_add_norm_sub x (finiteAvg f) y).trans
  linarith [norm_sub_le_norm_sub_add_norm_sub (finiteAvg f) (finiteAvg g) y]

/-- Equation (replace) for arbitrary multiplicative functions in the disk.
Any fixed squared-distance coefficient below half the phase threshold suffices. -/
theorem general_replacement (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    (he : 2*ε < fitCost α) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : Fin k → GeneralSite) (c : Fin k → Candidate),
      (∀ j, (s j).admissible X α) → (∀ j, (c j).matchesSite (s j) X D ε) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale X I →
      ‖joint a b (fun j => (s j).value) w I -
        joint a b (fun j => (s j).approx X (splitScale X α) (c j).H) w I‖ ≤ δ * X := by
  have hd : 0 < δ/3 := by positivity
  obtain ⟨W,hW,_,hb⟩ := choose_cap k _ (formSize_pos a b) (by norm_num : (0:ℝ) < 6) hd
  have hr := phase_replacement_uniform hGRH ha (mul_pos hM (smallPeriod_pos W)) hα hu hD hd
  filter_upwards [hr,transfer_fits (D:=D) W he,(split_grows hα).eventually_ge_atTop W,
    eventually_ge_atTop (formSize a b:ℝ),tendsto_log_atTop.eventually_ge_atTop 1]
    with X hp hf hz hx hl s c hs hc w hw I hI
  let N := ⌊formSize a b * X⌋₊
  let z := splitScale X α
  let v := enlargedWeight a b M W w s
  let U (j : Fin k) (σ : PrimeSigns X) := ((s j).realize W σ).value
  let V (j : Fin k) (σ : PrimeSigns X) := ((s j).realize W σ).approx X z (c j).H
  have hx' : 0 < X := (Nat.cast_pos.mpr (formSize_pos a b)).trans_le hx
  have hn := lin_in_scale ha hx hI
  have ht (j) := GeneralSite.split_le (hs j) hα hl
  have hR := hb X hx'.le N (form_scale_floor ha hx).2
  have h₁ := joint_to_avg (G:=fun j => (s j).value) (F:=U) (W:=W)
    ha hw hM hn s (fun j n _ => (s j).bound n) (fun j σ n _ => ((s j).realize W σ).bound n)
    (fun j => (s j).total_error hW (hz.trans (ht j)) (hs j).2 N)
  have h₂ := joint_to_avg (G:=fun j => (s j).approx X z (c j).H) (F:=V) (W:=W)
    ha hw hM hn s (fun j n h => (s j).approx_bound hx' (ht j) (c j).phase h)
    (fun j σ n _ => ((s j).realize W σ).approx_bound X z (c j).phase n)
    (fun j => (s j).approx_total hW hx' hz (ht j) (hs j).2 (c j).phase N)
  have h₁' := h₁.trans ((show (k:ℝ) * (4 * N / (W:ℝ)) ≤ k * (6 * N / (W:ℝ))
    by gcongr; norm_num).trans hR)
  refine (avg_transfer h₁' ?_ (h₂.trans hR)).trans_eq (by ring)
  intro σ
  have he' := hp (fun j => (s j).realize W (σ j)) c hs
    (fun j => hf _ (hs j).2 _ (hc j) (σ j)) v (enlarged_disk hw a b W s) I hI
  rw [← approx_joint] at he'
  exact he'

end
end AffineElliott
end
