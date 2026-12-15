module

public import AffineElliott.NoProgression

/-! # Theorem 7.1 with bounded-step detection -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ B : ℝ}

theorem Simultaneous.enlarge {v : Fin k → ℝ} {f : Fin k → ℕ → ℂ} {y : Fin k → ℝ}
    {Y K : ℝ} (h : Simultaneous v f y Y B) (hY : 0 ≤ Y) (hk : B ≤ K) :
    Simultaneous v f y Y K := by
  obtain ⟨t,ht,he⟩ := h
  exact ⟨t,ht.enlarge hY hk,fun j => (he j).enlarge hk⟩

theorem simultaneous_candidates (ha : Forms a b) (hα : 0 < α) (hB : 1 ≤ B) :
    ∀ᶠ Y : ℝ in atTop, ∀ s : Fin k → GeneralSite,
    Simultaneous (beta a b) (fun j => (s j).f) (fun j => (s j).cutoff) Y B →
    ∃ c : Fin k → Candidate, (∀ j, (c j).matchesSite (s j) Y (k+1) (fitCost α/4)) ∧
      (∀ j, ((c j).q:ℝ) ≤ B) ∧ Resonance (beta a b) (fun j => (c j).t) Y B := by
  have h₀ : 0 < fitCost α/4 := div_pos (fitCost_pos hα) (by norm_num)
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop B,
    loglog_grows.eventually_ge_atTop (B/(fitCost α/4)),eventually_ge_atTop 1,
    eventually_ge_atTop (amplification (beta a b)*B)] with Y hl he hy hp s h
  obtain ⟨t,ht,hc⟩ := h
  have hw (j : Fin k) : ∃ c : Candidate, c.standard (s j) k Y α ∧ (c.q:ℝ) ≤ B ∧ c.t = t j := by
    obtain ⟨q,hq,hq',χ,hχ,hd⟩ := hc j
    refine ⟨⟨q,hq,χ,hχ,t j⟩, ⟨hq'.trans hl,?_,hd.trans ?_⟩,hq',rfl⟩
    · apply (height_bound ha.2.2 hy (zero_le_one.trans hB) ht j).trans
      apply (mul_le_mul_of_nonneg_right hp (pow_nonneg (zero_le_one.trans hy) (k-1))).trans
      rw [← pow_succ']
      exact pow_le_pow_right₀ hy (by omega)
    · rw [mul_comm]
      exact (div_le_iff₀ h₀).mp he
  choose c hs hq he' using hw
  exact ⟨c,fun j => (hs j).matches (hB.trans hl),hq, by simpa only [he'] using ht⟩

/-- Theorem 7.1. The same K works for all candidates in the
conclusion and for detection of the original array. The model
approximation, including the missing-candidate case, is global_model. -/
theorem gowers_inverse (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (d : ℕ) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ Y : ℝ in atTop, ∀ s : Fin k → GeneralSite,
      (∀ j, (s j).admissible Y α) → ∀ w : ℕ → ℂ, Weight M w →
        δ ≤ globalGowers (d+1) (markedRow a b s w) Y →
        Simultaneous (beta a b) (fun j => (s j).f) (fun j => (s j).cutoff) Y K ∧
        Detected Y K (markedRow a b s w) := by
  obtain ⟨B,hB,hi⟩ := global_inverse hGRH ha hM hα hu d hδ
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hi.and (simultaneous_candidates ha hα hB))
  let K := fun i : ℕ => B+(i:ℝ)
  have hb (i) : B ≤ K i := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hK : Tendsto K atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_left (zero_le_one.trans hB))
      tendsto_natCast_atTop_atTop
  by_contra hfail
  have bad (i : ℕ) : ∃ Y : ℝ, max R (i:ℝ) ≤ Y ∧
      ∃ s : Fin k → GeneralSite, (∀ j, (s j).admissible Y α) ∧ ∃ w : ℕ → ℂ, Weight M w ∧
        δ ≤ globalGowers (d+1) (markedRow a b s w) Y ∧ ¬Detected Y (K i) (markedRow a b s w) := by
    by_contra! hn
    apply hfail
    refine ⟨K i,hB.trans (hb i),eventually_atTop.mpr ⟨max R (i:ℝ),?_⟩⟩
    intro Y hy s hs w hw he
    have hy' := (le_max_left _ _).trans hy
    have h₀ := (Nat.cast_nonneg i).trans ((le_max_right R _).trans hy)
    exact ⟨((hR Y hy').1 s hs w hw he).enlarge h₀ (hb i), hn Y hy s hs w hw he⟩
  choose X hx s hs w hw hl hd using bad
  have hX : Tendsto X atTop atTop :=
    tendsto_atTop_mono (fun i => (le_max_right _ _).trans (hx i)) tendsto_natCast_atTop_atTop
  have h' (i) := hR (X i) ((le_max_left _ _).trans (hx i))
  choose c hc hq ht using fun i => (h' i).2 (s i) ((h' i).1 _ (hs i) _ (hw i) (hl i))
  have he := no_progression_limit hGRH ha hM hα hu (show 1 ≤ (k:ℝ)+1 by simp)
    (show 2*(fitCost α/4) < fitCost α by linarith [fitCost_pos hα]) hX hK hw
    (Eventually.of_forall hs) (Eventually.of_forall hc) (zero_le_one.trans hB)
    (Eventually.of_forall hq) (Eventually.of_forall ht) (Eventually.of_forall hd) d
  obtain ⟨i,hi⟩ := (he.eventually_lt_const hδ).exists
  exact hi.not_ge (hl i)

end
end AffineElliott
end
