module

public import AffineElliott.FreeInverse

/-! # The model with the prescribed individual cutoffs and a frozen first site -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M d : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ}
  {v : Fin (k+1) → ℝ} {α K B R δ : ℝ} {X : ℕ → ℝ}
  {s : ℕ → Fin (k+1) → GeneralSite} {w : ℕ → ℕ → ℂ}
  {u : ℕ → ℝ} {c : ℕ → Fin k → Candidate} {e : ℕ → Fin (k+1) → Candidate}

theorem one_free : FreeAssumption 0 := fun h => (Nat.lt_irrefl _ h).elim

def freeCut (s : Fin (k+1) → GeneralSite) (x α : ℝ) (j : Fin (k+1)) :=
  if j = 0 then slowSplit (s 0).cutoff else splitScale x α

def freeModel (a : Fin (k+1) → ℕ) (b : Fin (k+1) → ℤ) (x α : ℝ)
    (s : Fin (k+1) → GeneralSite) (e : Fin (k+1) → Candidate) (w : ℕ → ℂ) :=
  siteRow a b (fun j => (s j).approx x (freeCut s x α j) (e j).H) w

def freezeFirst (s : Fin (k+1) → GeneralSite) (e : Fin (k+1) → Candidate) :
    Fin (k+1) → GeneralSite :=
  Fin.cons ((s 0).freeze (slowSplit (s 0).cutoff) (e 0)) (remaining s)

theorem free_split (x α : ℝ) (s : Fin (k+1) → GeneralSite) (e : Fin (k+1) → Candidate)
    (w : ℕ → ℂ) (n : ℕ) :
    freeModel a b x α s e w n =
      (s 0).approx x (slowSplit (s 0).cutoff) (e 0).H (lin (a 0) (b 0) n) *
        tailModel a b x α s (remaining e) w n := by
  rw [freeModel,Paired.split,Katai.row]
  simp [freeCut,tailModel,Paired.tailRow,siteRow,remaining,modelSite]

theorem frozen_split (x α : ℝ) (s : Fin (k+1) → GeneralSite) (e : Fin (k+1) → Candidate)
    (w : ℕ → ℂ) (n : ℕ) (hz : slowSplit (s 0).cutoff ≤ (s 0).cutoff) :
    (s 0).amplitude x (slowSplit (s 0).cutoff) (e 0).H *
      keepFirst a b x α (freezeFirst s e) (remaining e) w n =
      freeModel a b x α s e w n := by
  rw [free_split]
  have he (m : ℕ) : ((s 0).freeze (slowSplit (s 0).cutoff) (e 0)).value m =
      positivePart ((s 0).model (slowSplit (s 0).cutoff) (e 0).H) m := by
    rcases m.eq_zero_or_pos with h|h
    · simp [h,GeneralSite.value,marked,positivePart]
    rw [positivePart,ite_eq_right h.ne']
    exact GeneralSite.freeze_value _ hz h
  simp only [keepFirst,Katai.row,freezeFirst,Fin.cons_zero,he,GeneralSite.approx,
    tailModel,Paired.tailRow,siteRow,Fin.cons_succ,remaining,mul_assoc]

theorem FreeSites.split (h : FreeSites X s α) :
    ∀ᶠ i in atTop, slowSplit (s i 0).cutoff ≤ (s i 0).cutoff := by
  have hy : Tendsto (fun i => (s i 0).cutoff) atTop atTop :=
    tendsto_atTop.mpr fun R => (h R).mono fun _ hi => hi.1
  filter_upwards [(tendsto_log_atTop.comp hy).eventually_ge_atTop 1,hy.eventually_gt_atTop 0]
    with i hl hp
  exact slow_split_le hl hp

theorem FreeSites.freeze (h : FreeSites X s α) (e : ℕ → Fin (k+1) → Candidate) :
    FreeSites X (fun i => freezeFirst (s i) (e i)) α := by
  intro R
  filter_upwards [h R] with i hi
  exact ⟨hi.1,hi.2.1,fun j => hi.2.2 j⟩

theorem SystemFit.slow {s : Fin (k+1) → GeneralSite} {e : Fin (k+1) → Candidate} {x : ℝ}
    (h : SystemFit v s e x K) :
    TailFit v (freezeFirst s e) (e 0).t (remaining e) x K :=
  ⟨h.tail.1,fun j => h.tail.2 j⟩

theorem free_early (hG : FreeAssumption k) (ha : Forms a b) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (hK : 1 ≤ K) (hX : Tendsto X atTop atTop)
    (hs : FreeSites X s α) (hw : ∀ i, Weight M (w i))
    (ht : ∀ᶠ i in atTop, SystemFit (beta a b) (s i) (e i) (X i) K) (d : ℕ) :
    CubeSmall X d (fun i n => markedRow a b (s i) (w i) n -
      freeModel a b (X i) (α/2) (s i) (e i) (w i) n) := by
  have hs' := hs.lower hX (half_le_self hα.le)
  have hc := ht.mono fun _ hi => hi.tail
  have hslow : SlowTest X (fun i => (s i 0).demod (e i 0).t)
      (fun i => some (e i 0).flat) K := by
    intro R
    filter_upwards [hs R,ht] with i hi hi'
    exact ⟨hi.1,hi.2.1,(hi'.2 0).demod⟩
  have h₁ := replace_tail hG ha hM (half_pos hα) (by linarith) hK hX hs' hw hc d
  have h₂ := free_test ha hM (half_pos hα) (by linarith) hK hX hs' hw hc hslow d
  apply (h₁.add (h₂.scale (u:=fun _ => 2) (by norm_num : (0:ℝ) < 2)
    (Eventually.of_forall fun _ => (Complex.norm_ofNat 2).le))).congr hX
  exact Eventually.of_forall fun i n _ => by
    rw [GeneralSite.demod_error,free_split,keepFirst,Katai.row]
    ring

/-- Equation (freemodel), including the endpoint α = 1.
The auxiliary split α/2 is removed by two comparisons with the
same frozen first factor. -/
theorem free_replacement (hG : FreeAssumption k) (ha : Forms a b) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (hK : 1 ≤ K) (hX : Tendsto X atTop atTop)
    (hs : FreeSites X s α) (hw : ∀ i, Weight M (w i))
    (ht : ∀ᶠ i in atTop, SystemFit (beta a b) (s i) (e i) (X i) K) (d : ℕ) :
    CubeSmall X d (fun i n => markedRow a b (s i) (w i) n -
      freeModel a b (X i) α (s i) (e i) (w i) n) := by
  have h₀ := free_early hG ha hM hα hu hK hX hs hw ht d
  have hg := hs.freeze e
  have hc := ht.mono fun _ hi => hi.slow
  have h₁ := replace_tail hG ha hM hα hu hK hX hg hw hc d
  have h₂ := replace_tail hG ha hM (half_pos hα) (by linarith) hK hX
    (hg.lower hX (half_le_self hα.le)) hw hc d
  let P := fun i => (s i 0).amplitude (X i) (slowSplit (s i 0).cutoff) (e i 0).H
  have hp : ∀ᶠ i in atTop, ‖P i‖ ≤ 1 := by
    filter_upwards [hX.eventually_gt_atTop 0,hs.split] with i hx hi
    exact (s i 0).amplitude_bound hx hi (e i 0).phase
  apply (h₀.add ((h₁.sub h₂).scale zero_lt_one hp)).congr hX
  filter_upwards [hs.split] with i hi n _
  unfold P
  rw [← frozen_split _ _ _ _ _ _ hi,← frozen_split _ α _ _ _ _ hi]
  ring

end
end AffineElliott
end
