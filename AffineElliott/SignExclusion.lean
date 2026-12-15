module

public import AffineElliott.SignReturn
public import AffineElliott.PatchInversion
public import AffineElliott.FastParity
public import AffineElliott.CandidateSeparation
public import AffineElliott.LiouvilleDistance

/-! # Excluding a resonant system for every nonconstant Liouville parity -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open ErdosGRH
variable {k : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ}
  {v : Fin (k+1) → ℝ} {α K A : ℝ} {X : ℕ → ℝ}
  {s : ℕ → Fin (k+1) → GeneralSite} {e : Fin (k+1) → Bool}

theorem zero_charge (y : ℝ) :
    distSq (parityPhase false) (twist trivialFit.χ trivialFit.t) y = 0 := by
  change distSq _ (twist (1:DirichletCharacter ℂ 1) 0) _ = _
  rw [level_one_distance]
  simp [parityPhase,distSq,arch]

theorem parity_fast (hG : DirichletLNonvanishingRightOfHalf) (hA : 1 ≤ A)
    (hα : 0 < α) (hu : α ≤ 1) (K : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ s : GeneralSite, s.admissible x α →
      ∀ e : Bool, s.f = parityPhase e → ∀ c : Candidate, c.inBox x A → FixedFit s c K →
        e = false ∧ |c.t| ≤ 400 := by
  have ha := zero_lt_one.trans_le hA
  have hp : 0 < α - α / 2 := by linarith
  have hε : 0 < fitCost α / 4 := by have := fitCost_pos hα; positivity
  filter_upwards [liouville_distance hG ha.le hα (half_pos hα),matches_unique hG hα hu hA A,
    (tendsto_rpow_atTop ha).eventually_ge_atTop K,loglog_grows.eventually_gt_atTop (K/(α-α/2)),
    loglog_grows.eventually_ge_atTop (K/(fitCost α/4)),tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with x hl hm hq hd ht hx hx' s hs e he c hc hf
  have hb := hf.2
  rw [he] at hb
  cases e with
  | true =>
    have hh := hl _ hs.1 hs.2 c.q (hf.1.trans hq) c.χ c.t hc.2
    exact False.elim (((div_lt_iff₀' hp).mp hd).not_ge (hh.trans hb))
  | false =>
    have h₁ : c.matchesSite s x A (fitCost α/4) :=
      ⟨hc,hf.2.trans ((div_le_iff₀' hε).mp ht)⟩
    have h₂ : trivialFit.matchesSite s x A (fitCost α/4) := by
      refine ⟨⟨?_,?_⟩,?_⟩
      · simpa [trivialFit] using one_le_rpow hx ha.le
      · simpa [trivialFit] using (rpow_nonneg (zero_le_one.trans hx') A)
      rw [he,zero_charge]
      exact mul_nonneg hε.le (log_nonneg hx)
    have hh := (hm s hs c trivialFit h₁ h₂).2.2
    exact ⟨rfl,by simpa [trivialFit] using hh.le⟩

theorem first_height {c : Fin (k+1) → Candidate} {x : ℝ}
    (hr : Resonance v (fun j => (c j).t) x K)
    (ht : ∀ j : Fin k, |(c j.succ).t| ≤ 400) : |(c 0).t| ≤ K + k*400 := by
  have h := hr 0
  simp only [moment,Fin.val_zero,pow_zero,one_mul,mul_one,Fin.sum_univ_succ] at h
  let T := ∑ j : Fin k, (c j.succ).t
  have hh : |T| ≤ k*400 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (400:ℝ)
      fun j _ => ht j).trans_eq ?_)
    rw [card_univ,Fintype.card_fin,nsmul_eq_mul]
  simpa [T] using (abs_sub _ T).trans (add_le_add h hh)

theorem parity_noFit (hG : FreeAssumption k) (ha : Forms a b)
    (hα : 0 < α) (hu : α ≤ 1) (hX : Tendsto X atTop atTop) (hs : FreeSites X s α)
    (he : ∀ i j, (s i j).f = parityPhase (e j)) (ht : ∃ j, e j = true) :
    noFit (beta a b) X s := by
  intro D
  let K := max 1 D
  have hK : 1 ≤ K := le_max_left _ _
  have hB : K ≤ K + k*400 := le_add_of_nonneg_right (by positivity)
  let A := ((k+1:ℕ):ℝ)+1
  have hA : 1 ≤ A := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hm : ∀ᶠ i in atTop, ∀ j : Fin k, ∀ c : Candidate, c.inBox (X i) A →
      FixedFit (s i j.succ) c K → e j.succ = false ∧ |c.t| ≤ 400 := by
    refine eventually_all.mpr fun j => ?_
    have h := parity_fast (hG (Nat.zero_lt_of_lt j.isLt)) hA hα hu K
    filter_upwards [hX.eventually h,hs.tail] with i hi hs'
    exact hi _ (hs' j) _ (he _ _)
  filter_upwards [hm,hX.eventually (system_box ha hK),hX.eventually_ge_atTop 1,
    ((hs.growing hX hα).1 0).eventually (no_bounded_sign (hK.trans hB))] with i hi hb hx hl
  rintro ⟨c,hc⟩
  have h := hc.enlarge (zero_le_one.trans hx) (le_max_right 1 D)
  have hh (j : Fin k) := hi j _ (hb _ _ h _) (h.2 _)
  have h₀ := hl (c 0) ((h.2 0).1.trans hB) (first_height h.1 (fun j => (hh j).2))
  obtain ⟨j,hj⟩ := ht
  cases j using Fin.cases with
  | zero =>
    have hd := (h.2 0).2
    rw [he,hj] at hd
    exact h₀.not_ge (hd.trans hB)
  | succ j => simp [(hh j).1] at hj

end Directions

end
end AffineElliott
end
