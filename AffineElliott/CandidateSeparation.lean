module

public import AffineElliott.LocalHeights

/-! # Uniqueness of the arithmetic character for general sites -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH

theorem primeExtension {f : ℕ → ℂ} (hf : MultiplicativeDisk f) :
    CompleteDisk (fromPrimes f) := by
  refine ⟨by simp [fromPrimes],fun n _ => ?_,fun _ _ => fromPrimes_mul _⟩
  rw [fromPrimes,Finsupp.prod,Nat.support_factorization,norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hf.2.1 _ (Nat.mem_primeFactors.mp hp).1.pos)

theorem dist_primeExtension (f g : ℕ → ℂ) (Y : ℝ) :
    distSq (fromPrimes f) g Y = distSq f g Y := by
  refine sum_congr rfl fun p hp => ?_
  rw [fromPrimes_prime _ (mem_filter.mp hp).2]

variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ : ℝ} {A B Y : ℝ}

theorem Candidate.inBox.mono {c : Candidate} (hc : c.inBox Y A)
    (hY : 1 ≤ Y) (hl : 1 ≤ log Y) (he : A ≤ B) : c.inBox Y B :=
  ⟨hc.1.trans (rpow_le_rpow_of_exponent_le hl he),
   hc.2.trans (rpow_le_rpow_of_exponent_le hY he)⟩

theorem matches_unique (hGRH : DirichletLNonvanishingRightOfHalf)
    (hα : 0 < α) (hu : α ≤ 1) (hA : 1 ≤ A) (B : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ s : GeneralSite, s.admissible X α →
    ∀ c e : Candidate, c.matchesSite s X A (fitCost α/4) →
      e.matchesSite s X B (fitCost α/4) → c.q = e.q ∧ HEq c.χ e.χ ∧ |c.t-e.t| < 400 := by
  filter_upwards [eventually_ge_atTop 1,tendsto_log_atTop.eventually_ge_atTop 1,
    separate_twists hGRH (hA.trans (le_max_left A B)) hα] with X hx hl hs s ha c e hc he
  have hc' := hc.1.mono hx hl (le_max_left A B)
  have he' := he.1.mono hx hl (le_max_right A B)
  have hm := primeExtension s.mult
  obtain ⟨h,ht⟩ := hs _ ha.1 ha.2 _ _ hm hm (fun _ _ => rfl) _ _ hc'.1 he'.1
    c.χ e.χ c.t e.t hc'.2 he'.2 (by
      rw [dist_primeExtension,dist_primeExtension]
      refine (add_le_add hc.2 he.2).trans ?_
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (log_nonneg hl)
      unfold fitCost
      nlinarith [mul_le_mul_of_nonneg_left hu hα.le])
  exact ⟨(h.unique c.primitive e.primitive).1,(h.unique c.primitive e.primitive).2,ht⟩

theorem supplied_capture (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hA : 1 ≤ A) (C : ℝ) (d : ℕ) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ Y : ℝ in atTop, ∀ H : ℕ, B ≤ H →
      ∀ s : Fin k → GeneralSite, (∀ j, (s j).admissible Y α) →
      ∀ w : ℕ → ℂ, Weight M w →
        δ*Y ≤ maxTotal Y H C (blockGowers (d+1) (markedRow a b s w)) →
        ∀ c : Fin k → Candidate, (∀ j, (c j).matchesSite (s j) Y A (fitCost α/4)) →
          ∀ j, ((c j).q:ℝ) ≤ B := by
  obtain ⟨B,hB,hc⟩ := local_capture hGRH ha hM hα hu C d hδ
  refine ⟨B,hB,?_⟩
  have hf : 0 < fitCost α/4 := by have := fitCost_pos hα; positivity
  filter_upwards [matches_unique hGRH hα hu hA B,eventually_ge_atTop B,
    tendsto_log_atTop.eventually_ge_atTop B,loglog_grows.eventually_ge_atTop (B/(fitCost α/4))]
    with Y hsep hy hl hll H hh s hs w hw hm c he j
  obtain ⟨e,he'⟩ := hc Y H hy hh s hs w hw hm j
  have hmatch := he'.matches hB hl (by rw [mul_comm]; exact (div_le_iff₀ hf).mp hll)
  rw [(hsep _ (hs j) _ _ (he j) hmatch).1]
  exact he'.1

/-- The enlarged standard box used in the profile statement. -/
def Candidate.localStandard (c : Candidate) (s : GeneralSite) (k d : ℕ) (Y α : ℝ) :=
  c.standard s (k+d) Y α

theorem localStandard_matches {c : Candidate} {s : GeneralSite} {d : ℕ}
    (he : c.localStandard s k d Y α) (hl : 1 ≤ log Y) :
    c.matchesSite s Y ((k:ℝ)+d+1) (fitCost α/4) := by
  simpa only [Nat.cast_add] using Candidate.standard.matches he hl

theorem local_standard_capture (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (C : ℝ) (d : ℕ) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ Y : ℝ in atTop, ∀ H : ℕ, B ≤ H → H ≤ (closedDyad Y).card →
      ∀ s : Fin k → GeneralSite, (∀ j, (s j).admissible Y α) →
      ∀ w : ℕ → ℂ, Weight M w →
        δ*Y ≤ maxTotal Y H C (blockGowers (d+1) (markedRow a b s w)) →
        ∃ c : Fin k → Candidate, ∀ j, (c j).localStandard (s j) k d Y α := by
  obtain ⟨B,hB,hc⟩ := local_inverse hGRH ha hM hα hu C d hδ
  refine ⟨B,hB,?_⟩
  have hf : 0 < fitCost α/4 := by have := fitCost_pos hα; positivity
  filter_upwards [eventually_ge_atTop B,tendsto_log_atTop.eventually_ge_atTop B,
    loglog_grows.eventually_ge_atTop (B/(fitCost α/4))]
    with Y hy hl hll H hh hH s hs w hw hm
  obtain ⟨c,he⟩ := hc Y H hy hh hH s hs w hw hm
  have hx := zero_lt_one.trans_le (hB.trans hy)
  refine ⟨c,fun j => ⟨(he.1 j).1.trans hl,(he.2.2 j).trans ?_,
    (he.1 j).2.trans (by rw [mul_comm]; exact (div_le_iff₀ hf).mp hll)⟩⟩
  have hr : Y/H ≤ Y := div_le_self hx.le (hB.trans hh)
  have hk := ha.1
  calc
    _ ≤ Y * Y^(k-1) * Y^(d+1) := by gcongr
    _ = Y^(k+d+1) := by rw [← pow_succ',← pow_add]; congr 1; omega

def conductorsEscape (c : ℕ → Fin k → Candidate) :=
  ∀ B : ℝ, ∀ᶠ i in atTop, ∃ j, B < (c i j).q

variable {X : ℕ → ℝ} {H : ℕ → ℕ} {w : ℕ → ℕ → ℂ}
    {s : ℕ → Fin k → GeneralSite} {c : ℕ → Fin k → Candidate}

theorem local_escape (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hA : 1 ≤ A)
    (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A (fitCost α/4))
    (hesc : conductorsEscape c) (C : ℝ) (d : ℕ) :
    UniformSmall X H C d (fun i => markedRow a b (s i) (w i)) := by
  intro ε hε
  obtain ⟨B,_,hb⟩ := supplied_capture hGRH ha hM hα hu hA C d hε
  filter_upwards [hX.eventually hb,(tendsto_natCast_atTop_atTop.comp hH).eventually_ge_atTop B,
    hesc B,hs,hc] with i hi hh he hs' hc'
  rw [Real.norm_of_nonneg (maxTotal_nonneg zero_le_one
    (fun u m _ _ => blockGowers_le_one d u m fun n _ => markedRow_bound (hw i) a b n))]
  apply le_of_not_gt
  intro h
  obtain ⟨j,hj⟩ := he
  exact hj.not_ge (hi _ hh _ hs' _ (hw i) h.le _ hc' j)

theorem local_missing (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hxs : ∀ᶠ i in atTop, H i ≤ (closedDyad (X i)).card)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (C : ℝ) (d : ℕ)
    (hmiss : ∀ᶠ i in atTop, ¬ ∃ c : Fin k → Candidate,
      ∀ j, (c j).localStandard (s i j) k d (X i) α) :
    UniformSmall X H C d (fun i => markedRow a b (s i) (w i)) := by
  intro ε hε
  obtain ⟨B,_,hb⟩ := local_standard_capture hGRH ha hM hα hu C d hε
  filter_upwards [hX.eventually hb,(tendsto_natCast_atTop_atTop.comp hH).eventually_ge_atTop B,
    hmiss,hs,hxs] with i hi hh he hs' hx'
  rw [Real.norm_of_nonneg (maxTotal_nonneg zero_le_one
    (fun u m _ _ => blockGowers_le_one d u m fun n _ => markedRow_bound (hw i) a b n))]
  exact le_of_not_gt fun h => he (hi _ hh hx' _ hs' _ (hw i) h.le)

end
end AffineElliott
end
