module

public import AffineElliott.FreeSites

/-! # Changing the fast sites while retaining the first multiplicative function -/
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

def tailModel (a : Fin (k+1) → ℕ) (b : Fin (k+1) → ℤ) (x α : ℝ)
    (s : Fin (k+1) → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) :=
  Paired.tailRow a b (fun j => modelSite x α (s j.succ) (c j)) w

def keepFirst (a : Fin (k+1) → ℕ) (b : Fin (k+1) → ℤ) (x α : ℝ)
    (s : Fin (k+1) → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) :=
  Katai.row (a 0) (b 0) (s 0).value (tailModel a b x α s c w)

theorem replace_tail (hG : FreeAssumption k) (ha : Forms a b) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (hK : 1 ≤ K) (hX : Tendsto X atTop atTop)
    (hs : FreeSites X s α) (hw : ∀ i, Weight M (w i))
    (ht : ∀ᶠ i in atTop, TailFit (beta a b) (s i) (u i) (c i) (X i) K) (d : ℕ) :
    CubeSmall X d (fun i n => markedRow a b (s i) (w i) n -
      keepFirst a b (X i) α (s i) (c i) (w i) n) := by
  by_cases hk : k = 0
  · subst k
    apply CubeSmall.of_bound
    intro ε hε
    exact Eventually.of_forall fun i => by
      simpa [markedRow,siteRow,Fin.prod_univ_succ,keepFirst,Katai.row,tailModel,
        Paired.tailRow,mul_comm,globalGowers,blockGowers_zero] using hε.le
  let m := fun j : Fin (k+1) => decide (j ≠ 0)
  let T (i) : Fin (k+1) → Candidate := Fin.cons trivialFit (c i)
  let A := ((k+1:ℕ):ℝ)+1
  have ht' := tail_matches ha hα hK hX ht
  have hc : ∀ᶠ i in atTop, ∀ j, m j = true →
      (T i j).matchesSite (s i j) (X i) A (fitCost α/4) := by
    filter_upwards [ht'] with i hi j
    cases j using Fin.cases
    · simp [m]
    next j => simpa [m,T,A] using hi j
  have had : ∀ᶠ i in atTop, ∀ j, m j = true → (s i j).admissible (X i) α := by
    filter_upwards [hs.tail] with i hi j
    cases j using Fin.cases
    · simp [m]
    next j => exact fun _ => hi j
  have hh := PartialModel.global (hG (Nat.pos_of_ne_zero hk)) ha hM hα hu
    (by unfold A;linarith [Nat.cast_nonneg (α:=ℝ) (k+1)] : 1 ≤ A) (by linarith [fitCost_pos hα] : 2*(fitCost α/4) < fitCost α)
    hX (hs.growing hX hα) had hc hw d
  refine CubeSmall.congr hh hX (Eventually.of_forall fun i n _ => ?_)
  rw [Paired.split]
  simp only [PartialModel.general,m,decide_eq_true_eq,ne_eq,Fin.succ_ne_zero,not_false_eq_true,not_true,
    ↓reduceIte,T,Fin.cons_succ,Katai.row,Paired.tailRow,keepFirst,tailModel,siteRow]

theorem free_test (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1/2)
    (hK : 1 ≤ K) (hX : Tendsto X atTop atTop) (hs : FreeSites X s α)
    (hw : ∀ i, Weight M (w i))
    (ht : ∀ᶠ i in atTop, TailFit (beta a b) (s i) (u i) (c i) (X i) K)
    {o : ℕ → Option Candidate} (h : SlowTest X (fun i => (s i 0).demod (u i)) o B)
    (d : ℕ) :
    CubeSmall X d (fun i n =>
      SlowTest.modulated ((s i 0).demod (u i)) (X i) (o i) (u i) (lin (a 0) (b 0) n) *
        tailModel a b (X i) α (s i) (c i) (w i) n) := by
  have hc := tail_matches ha hα hK hX ht
  exact h.models ha (zero_le_one.trans hK) hM hX hw (ht.mono fun _ hi => hi.1)
    (by linarith [Nat.cast_nonneg (α:=ℝ) (k+1)] : 1 ≤ ((k+1:ℕ):ℝ)+1) (hc.mono fun _ hi j => (hi j).1)
    (ht.mono fun _ hi j => (hi.2 j).1) hα hu (S:=fun i => remaining (s i)) hs.tail d

theorem free_exclusion (hG : FreeAssumption k) (ha : Forms a b) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (hK : 1 ≤ K) (hX : Tendsto X atTop atTop)
    (hs : FreeSites X s α) (hw : ∀ i, Weight M (w i))
    (ht : ∀ᶠ i in atTop, TailFit (beta a b) (s i) (u i) (c i) (X i) K)
    (h : SlowTest X (fun i => (s i 0).demod (u i)) (fun _ => none) B) (d : ℕ) :
    CubeSmall X d (fun i => markedRow a b (s i) (w i)) := by
  have hs' := hs.lower hX (half_le_self hα.le)
  have h₁ := replace_tail hG ha hM (half_pos hα) (by linarith) hK hX hs' hw ht d
  have h₂ := free_test ha hM (half_pos hα) (by linarith) hK hX hs' hw ht h d
  apply (h₁.add h₂).congr hX
  exact Eventually.of_forall fun i n _ => by
    rw [SlowTest.modulated,GeneralSite.testOne,GeneralSite.demod_value,keepFirst,Katai.row,
      sub_add_cancel]

end
end AffineElliott
end
