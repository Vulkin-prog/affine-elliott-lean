module

public import AffineElliott.ReplaceTail

/-! # The simultaneous inverse theorem with one unrestricted threshold -/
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

theorem FreeRange.lower {s : Fin (k+1) → GeneralSite} {x : ℝ} (h : FreeRange s x α K)
    (hle : B ≤ K) : FreeRange s x α B := ⟨hle.trans h.1,h.2⟩

theorem FixedFit.enlarge {s : GeneralSite} {e : Candidate} (h : FixedFit s e K)
    (hle : K ≤ B) : FixedFit s e B := ⟨h.1.trans hle,h.2.trans hle⟩

theorem SystemFit.enlarge {s : Fin (k+1) → GeneralSite} {e : Fin (k+1) → Candidate} {x : ℝ}
    (h : SystemFit v s e x K) (hx : 0 ≤ x) (hle : K ≤ B) : SystemFit v s e x B :=
  ⟨h.1.enlarge hx hle,fun j => (h.2 j).enlarge hle⟩

theorem TailFit.restore {s : Fin (k+1) → GeneralSite} {c : Fin k → Candidate} {x u : ℝ}
    (h : TailFit v s u c x K) (hx : 1 ≤ x) {e : Candidate}
    (he : BoundedFit ((s 0).demod u).f (s 0).cutoff e R)
    (hk : K ≤ B) (hr : R ≤ B) (hm : K + momentWeight v * R ≤ B) :
    ∃ c' : Fin (k+1) → Candidate, SystemFit v s c' x B := by
  let e' : Candidate := ⟨e.q,e.pos,e.χ,e.primitive,u+e.t⟩
  let T : Fin (k+1) → Candidate := Fin.cons e' c
  have hh : FixedFit (s 0) e' R := by
    refine ⟨he.1,?_⟩
    exact ((s 0).demod_distance u e.χ e.t).symm.trans_le he.2.2
  have h₀ := (abs_nonneg _).trans he.2.1
  refine ⟨T,(h.1.adjust hx h₀ ?_).enlarge (zero_le_one.trans hx) hm,?_⟩
  · intro j
    cases j using Fin.cases
    · simpa [T,tailHeights,e'] using he.2.1
    simp [T,tailHeights,h₀]
  intro j
  cases j using Fin.cases
  · exact hh.enlarge hr
  next j => exact (h.2 j).enlarge hk

theorem free_preliminary (hG : FreeAssumption k) (ha : Forms a b) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (d : ℕ) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ x : ℝ in atTop, ∀ s : Fin (k+1) → GeneralSite,
      FreeRange s x α K → ∀ w, Weight M w → δ ≤ globalGowers (d+1) (markedRow a b s w) x →
      ∃ u : ℝ, ∃ c : Fin k → Candidate, TailFit (beta a b) s u c x K := by
  by_cases hk : k = 0
  · subst k
    refine ⟨1,le_rfl,Eventually.of_forall fun x s _ _ _ _ =>
      ⟨0,Fin.elim0,fun l => ?_,fun j => Fin.elim0 j⟩⟩
    have he : l = 0 := by omega
    simp [moment,he,tailHeights]
  obtain ⟨K,hK,h⟩ := fast_capture (hG (Nat.pos_of_ne_zero hk)) ha hM hα hu d hδ
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with x hx s hs w hw hlarge
  exact Paired.Preliminary.tail (hx s hs.1 hs.2.2 w hw hlarge)

/-- The simultaneous conclusion in Theorem 8.1. The same constant
bounds the level, the squared distance, the normalized moments and
the minimum admissible first cutoff. -/
theorem free_inverse (hG : FreeAssumption k) (ha : Forms a b) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (d : ℕ) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (x : ℝ) (s : Fin (k+1) → GeneralSite),
      FreeRange s x α B → ∀ w, Weight M w → δ ≤ globalGowers (d+1) (markedRow a b s w) x →
      ∃ c : Fin (k+1) → Candidate, SystemFit (beta a b) s c x B := by
  obtain ⟨K,hK,h⟩ := free_preliminary hG ha hM hα hu d hδ
  obtain ⟨Y,hY⟩ := eventually_atTop.mp h
  let L (i : ℕ) := max (max K Y) (max (i:ℝ) (K + momentWeight (beta a b)*i))
  have hk (i) : K ≤ L i := (le_max_left ..).trans (le_max_left ..)
  have hy (i) : Y ≤ L i := (le_max_right ..).trans (le_max_left ..)
  have hi (i : ℕ) : (i:ℝ) ≤ L i := (le_max_left ..).trans (le_max_right ..)
  have hm (i : ℕ) : K+momentWeight (beta a b)*i ≤ L i := (le_max_right ..).trans (le_max_right ..)
  by_contra! hn
  choose X s hs w hw hlarge hno using fun i : ℕ => hn (L i) (hK.trans (hk _))
  have hg (i) : L i ≤ X i := (hs i).1.trans (hs i).2.1
  have ht : Tendsto L atTop atTop := tendsto_atTop_mono hi tendsto_natCast_atTop_atTop
  have hX := tendsto_atTop_mono hg ht
  have hs' : FreeSites X s α := fun R => (ht.eventually_ge_atTop R).mono fun i h => (hs i).lower h
  choose u c hc using fun i => hY (X i) ((hy i).trans (hg i)) _ ((hs i).lower (hk i))
    _ (hw i) (hlarge i)
  have hslow : SlowTest X (fun i => (s i 0).demod (u i)) (fun _ => none) 1 := by
    intro R
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop R] with i hr
    refine ⟨hr.trans ((hi i).trans (hs i).1),(hs i).2.1,fun e he => ?_⟩
    obtain ⟨e',he'⟩ := (hc i).restore (hK.trans ((hk i).trans (hg i))) (he.mono hr)
      (hk i) (hi i) (hm i)
    exact hno i e' he'
  have hsmall := free_exclusion hG ha hM hα hu hK hX hs' hw (Eventually.of_forall hc) hslow d
  obtain ⟨i,he⟩ := (hsmall.bound hδ).exists
  exact he.not_ge (hlarge i)

end
end AffineElliott
end
