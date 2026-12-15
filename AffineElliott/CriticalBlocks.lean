module

public import AffineElliott.RealMaximal

/-! # A shortest exceptional block suffices for a maximal estimate -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {C δ L Y : ℝ} {h : ℕ} {f : ℕ → ℕ → ℝ}

theorem maxTotal_const (hY : 1 ≤ Y) (hδ : 0 ≤ δ)
    (hf : ∀ u m, 0 < m → h ≤ m → Ico u (u+m) ⊆ closedDyad Y → f u m ≤ δ) :
    maxTotal Y h C f ≤ 2*Y*δ := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (closedDyad_card hY) hδ)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => localSup_le hδ fun u m hm => hf u m hm.1 hm.2.1 hm.2.2.1

theorem critical_block (hY : 1 ≤ Y) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hb : ∀ u m, 0 < m → Ico u (u+m) ⊆ closedDyad Y → f u m ≤ L)
    (hl : 4*δ*Y < maxTotal Y h C f) :
    ∃ u m, 0 < m ∧ h ≤ m ∧ Ico u (u+m) ⊆ closedDyad Y ∧ δ < f u m ∧
      δ*Y < maxTotal Y m C f := by
  let P := fun m => ∃ u, 0 < m ∧ h ≤ m ∧ Ico u (u+m) ⊆ closedDyad Y ∧ δ < f u m
  have hp : ∃ m, P m := by
    by_contra hn
    have he := maxTotal_const (C:=C) (h:=h) (f:=f) hY hδ.le (fun u m hm hh hu =>
      le_of_not_gt fun h' => hn ⟨m,u,hm,hh,hu,h'⟩)
    nlinarith
  let m := Nat.find hp
  obtain ⟨u,hm,hh,hu,he⟩ := show P m from Nat.find_spec hp
  refine ⟨u,m,hm,hh,hu,he,?_⟩
  have hs : maxTotal Y h C f ≤ 2*Y*δ + maxTotal Y m C f := by
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right (closedDyad_card hY) hδ.le) le_rfl)
    rw [← nsmul_eq_mul,← sum_const,maxTotal,maxTotal,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have ht : ∀ a n, AdmissibleBlock (closedDyad Y) m C x a n → f a n ≤ L :=
      fun a n ha => hb a n ha.1 ha.2.2.1
    have hn := localSup_nonneg hL ht
    apply localSup_le (add_nonneg hδ.le hn)
    intro a n ha
    by_cases h' : δ < f a n
    · have hr : m ≤ n := Nat.find_min' hp ⟨a,ha.1,ha.2.1,ha.2.2.1,h'⟩
      exact (localSup_ge hL ht ⟨ha.1,hr,ha.2.2⟩).trans (le_add_of_nonneg_left hδ.le)
    exact (le_of_not_gt h').trans (le_add_of_nonneg_right hn)
  nlinarith

theorem counterseq {P : ℕ → Prop} (h : ¬ ∀ᶠ i in atTop, P i) :
    ∃ I : ℕ → ℕ, Tendsto I atTop atTop ∧ ∀ i, ¬ P (I i) := by
  have hh (n : ℕ) : ∃ i ≥ n, ¬ P i := by
    by_contra! he
    exact h (eventually_atTop.mpr ⟨n,he⟩)
  choose I hi hp using hh
  exact ⟨I,tendsto_atTop_mono hi tendsto_id,hp⟩

variable {X : ℕ → ℝ} {H : ℕ → ℕ} {F : ℕ → ℕ → ℕ → ℝ}

/-- A maximal error cannot persist if it vanishes on individual blocks
of bounded frequency and in the maximal estimate at divergent frequency.
No monotonicity of the frequency in the block length is needed. -/
theorem local_dichotomy (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hL : 0 ≤ L)
    (hb : ∀ᶠ i in atTop, ∀ u m, 0 < m → Ico u (u+m) ⊆ closedDyad (X i) → F i u m ≤ L)
    (B : ℕ → ℕ → ℝ)
    (hlow : ∀ (I u m : ℕ → ℕ), Tendsto I atTop atTop → Tendsto m atTop atTop →
      (∀ᶠ i in atTop, X (I i) ≤ u i) → ∀ K, (∀ᶠ i in atTop, B (I i) (m i) ≤ K) →
      Tendsto (fun i => F (I i) (u i) (m i)) atTop (𝓝 0))
    (hhigh : ∀ (I m : ℕ → ℕ), Tendsto I atTop atTop → Tendsto m atTop atTop →
      (∀ᶠ i in atTop, (m i:ℝ) ≤ 2*X (I i)) →
      Tendsto (fun i => B (I i) (m i)) atTop atTop →
      LocalSmall (X ∘ I) m C (F ∘ I)) : LocalSmall X H C F := by
  intro ε hε
  by_contra hn
  let δ := ε/4
  have hδ : 0 < δ := by unfold δ; positivity
  have he : ¬ ∀ᶠ i in atTop, ¬ ∃ u m, 0 < m ∧ H i ≤ m ∧
      Ico u (u+m) ⊆ closedDyad (X i) ∧ δ < F i u m ∧
      δ*X i < maxTotal (X i) m C (F i) := by
    intro he
    apply hn
    filter_upwards [he,hb,hX.eventually_ge_atTop 1] with i hi hb' hx
    rw [Real.norm_of_nonneg (maxTotal_nonneg hL hb')]
    apply le_of_not_gt
    intro hh
    exact hi (critical_block hx hL hδ hb' (by rwa [show 4*δ = ε by unfold δ;ring]))
  obtain ⟨I,hi,hh⟩ := counterseq he
  push Not at hh
  choose u m hm hge hsub hval hlarge using hh
  have ht := hX.comp hi
  have hm' := tendsto_atTop_mono hge (hH.comp hi)
  have hu : ∀ᶠ i in atTop, X (I i) ≤ u i :=
    (ht.eventually_ge_atTop 0).mono fun i hx => block_left hx (hm i) (hsub i)
  have hsize : ∀ᶠ i in atTop, (m i:ℝ) ≤ 2*X (I i) := by
    filter_upwards [ht.eventually_ge_atTop 1] with i hx
    exact le_trans (Nat.cast_le.mpr (show m i ≤ (closedDyad (X (I i))).card by
      simpa using card_le_card (hsub i))) (closedDyad_card hx)
  have htop : Tendsto (fun i => B (I i) (m i)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro K
    by_contra hn'
    obtain ⟨R,hr,hr'⟩ := counterseq hn'
    have hl := hlow (I ∘ R) (u ∘ R) (m ∘ R) (hi.comp hr) (hm'.comp hr) (hr.eventually hu)
      K (Eventually.of_forall fun i => le_of_not_ge (hr' i))
    obtain ⟨i,h⟩ := (hl.eventually_lt_const hδ).exists
    exact h.not_ge (hval (R i)).le
  have hs := hhigh I m hi hm' hsize htop
  obtain ⟨i,h⟩ := (hs δ hδ).exists
  exact (hlarge i).not_ge ((le_abs_self _).trans h)

end
end AffineElliott
end
