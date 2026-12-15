module

public import AffineElliott.Inverse

/-! # Uniform transfer of candidates and the missing-candidate assertion -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M W : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X α D δ ε : ℝ}
  {s : GeneralSite} {c : Candidate}

def Candidate.matchesSite (c : Candidate) (s : GeneralSite) (X D ε : ℝ) :=
  c.inBox X D ∧ distSq s.f (twist c.χ c.t) s.cutoff ≤ ε * log (log X)

/-- The prescribed search region in equation (choose). -/
def Candidate.standard (c : Candidate) (s : GeneralSite) (k : ℕ) (X α : ℝ) :=
  (c.q:ℝ) ≤ log X ∧ |c.t| ≤ X^(k+1) ∧
    distSq s.f (twist c.χ c.t) s.cutoff ≤ fitCost α/4 * log (log X)

theorem Candidate.standard.matches {k : ℕ} (h : c.standard s k X α) (hl : 1 ≤ log X) :
    c.matchesSite s X (k+1) (fitCost α/4) := by
  refine ⟨⟨h.1.trans ?_,?_⟩,h.2.2⟩
  · exact (rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_le hl (by simp))
  · simpa only [← Nat.cast_one (R:=ℝ),← Nat.cast_add,rpow_natCast] using h.2.1

theorem GeneralSite.split_le (had : s.admissible X α) (hα : 0 < α) (hl : 1 ≤ log X) :
    splitScale X α ≤ s.cutoff :=
  (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hl (by linarith : α/3 ≤ α))).trans had.1

theorem transfer_fits (W : ℕ) (he : 2*ε < fitCost α) :
    ∀ᶠ X : ℝ in atTop, ∀ s : GeneralSite, s.cutoff ≤ X → ∀ c : Candidate,
      c.matchesSite s X D ε → ∀ σ : PrimeSigns X, c.fits (s.realize W σ) X D (fitCost α) := by
  have h := sub_pos.mpr he
  filter_upwards [loglog_grows.eventually_ge_atTop (lowLoss W/(fitCost α-2*ε))]
    with X hx s hs c hc σ
  refine ⟨hc.1.1,hc.1.2,?_⟩
  apply (signed_fit s.mult (twist_disk c.χ c.t).2.1 hs W σ).trans
  linarith [(div_le_iff₀ h).mp hx,hc.2]

theorem fitCost_pos (hα : 0 < α) : 0 < fitCost α := by unfold fitCost; positivity

theorem standard_choice (ha : Forms a b) (hα : 0 < α) {K : ℝ} (hK : 1 ≤ K) :
    ∀ᶠ X : ℝ in atTop, ∀ s : Fin k → GeneralSite,
    Simultaneous (beta a b) (fun j => (s j).f) (fun j => (s j).cutoff) X K →
      ∀ j, ∃ c : Candidate, c.standard (s j) k X α := by
  have h₁ := fitCost_pos hα
  have h₂ : 0 < fitCost α/4 := by positivity
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop K,
    loglog_grows.eventually_ge_atTop (K/(fitCost α/4)),
    eventually_ge_atTop 1,eventually_ge_atTop (amplification (beta a b)*K)]
    with X hl he hx hp s hs j
  obtain ⟨t,ht,hc⟩ := hs
  obtain ⟨q,hq,hq',χ,hχ,hd⟩ := hc j
  refine ⟨⟨q,hq,χ,hχ,t j⟩,hq'.trans hl,?_,hd.trans ?_⟩
  · apply (height_bound ha.2.2 hx (zero_le_one.trans hK) ht j).trans
    apply (mul_le_mul_of_nonneg_right hp (pow_nonneg (zero_le_one.trans hx) (k-1))).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ hx (by omega)
  · rw [mul_comm]
    exact (div_le_iff₀ h₂).mp he

/-- The last assertion of Theorem 4.1. The threshold and the search box
are those of (choose), with ordinary multiplicativity throughout. -/
theorem missing_candidate (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ s : Fin k → GeneralSite, (∀ j, (s j).admissible X α) →
      (∃ j, ¬ ∃ c : Candidate, c.standard (s j) k X α) →
      ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale X I →
      ‖joint a b (fun j => (s j).value) w I‖ < δ * X := by
  obtain ⟨K,hK,h⟩ := inverse_at hGRH ha hM hα hu δ hδ
  filter_upwards [h,standard_choice ha hα hK] with X hi hc s hs hn w hw I hI
  obtain ⟨j,hj⟩ := hn
  exact lt_of_not_ge fun hl => hj (hc s (hi I hI _ _ (fun j => (s j).mult)
    (fun j => (s j).bounded) w hw (fun j => (s j).cutoff) hs hl) j)

end
end AffineElliott
end
