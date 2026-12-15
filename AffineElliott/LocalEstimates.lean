module

public import AffineElliott.CriticalBlocks
public import AffineElliott.CandidateSeparation

/-! # Maximal estimates for weighted sums of block errors -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {X : ℕ → ℝ} {H : ℕ → ℕ} {C L K : ℝ} {F G : ℕ → ℕ → ℕ → ℝ}

def OnBlocks (X : ℕ → ℝ) (P : ℕ → ℕ → ℕ → Prop) :=
  ∀ᶠ i in atTop, ∀ u m, 0 < m → Ico u (u+m) ⊆ closedDyad (X i) → P i u m

theorem LocalSmall.mul_le (hf : LocalSmall X H C F) (hX : Tendsto X atTop atTop)
    (hk : 0 ≤ K) (hl : 0 ≤ L)
    (h : OnBlocks X fun i u m => G i u m ≤ K * F i u m ∧ F i u m ≤ L) :
    LocalSmall X H C G := by
  intro ε hε
  filter_upwards [negligible_mul K hf hX ε hε,h] with i hi hb
  rw [Real.norm_of_nonneg (maxTotal_nonneg (mul_nonneg hk hl) (fun u m hm hu =>
    (hb u m hm hu).1.trans (mul_le_mul_of_nonneg_left (hb u m hm hu).2 hk)))]
  refine le_trans ?_ ((le_abs_self _).trans hi)
  unfold maxTotal
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  have hs : ∀ u m, AdmissibleBlock (closedDyad (X i)) (H i) C x u m → F i u m ≤ L :=
    fun u m h => (hb u m h.1 h.2.2.1).2
  exact localSup_le (mul_nonneg hk (localSup_nonneg hl hs)) fun u m h =>
    (hb u m h.1 h.2.2.1).1.trans (mul_le_mul_of_nonneg_left (localSup_ge hl hs h) hk)

theorem localSmall_constant (hX : Tendsto X atTop atTop) {g : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0)) : LocalSmall X H C (fun i _ _ => |g i|) := by
  intro ε hε
  have hh := tendsto_zero_iff_norm_tendsto_zero.mp hg
  filter_upwards [hX.eventually_ge_atTop 1,hh.eventually_le_const (half_pos hε)] with i hi hh'
  rw [Real.norm_of_nonneg (maxTotal_nonneg (abs_nonneg (g i)) (fun _ _ _ _ => le_rfl))]
  apply (maxTotal_const hi (half_pos hε).le (fun _ _ _ _ _ => hh')).trans_eq
  ring

theorem LocalSmall.with_constant {g : ℕ → ℝ} (h : LocalSmall X H C F)
    (hX : Tendsto X atTop atTop) (hg : Tendsto g atTop (𝓝 0)) (hl : 0 ≤ L)
    (hb : OnBlocks X fun i u m => G i u m ≤ F i u m + |g i| ∧ F i u m ≤ L) :
    LocalSmall X H C G := by
  have hh := (tendsto_zero_iff_norm_tendsto_zero.mp hg).eventually_le_const zero_lt_one
  have hv : LocalSmall X H C (fun i u m => F i u m + |g i|) :=
    h.add (localSmall_constant hX hg) hl zero_le_one
      ((show ∀ᶠ i in atTop, ∀ u m, 0 < m → Ico u (u+m) ⊆ closedDyad (X i) →
        G i u m ≤ F i u m + |g i| ∧ F i u m ≤ L from hb).and hh |>.mono
          fun i hi u m hm hu => ⟨(hi.1 u m hm hu).2,hi.2⟩)
  apply hv.mono (add_nonneg hl zero_le_one)
  filter_upwards [hb,hh] with i hi hi' u m hm hu
  exact ⟨(hi u m hm hu).1,add_le_add (hi u m hm hu).2 hi'⟩

theorem LocalSmall.alternatives (P : ℕ → Prop)
    (h₁ : ∀ I : ℕ → ℕ, Tendsto I atTop atTop → (∀ i, P (I i)) →
      LocalSmall (X ∘ I) (H ∘ I) C (F ∘ I))
    (h₂ : ∀ I : ℕ → ℕ, Tendsto I atTop atTop → (∀ᶠ i in atTop, ¬ P (I i)) →
      LocalSmall (X ∘ I) (H ∘ I) C (F ∘ I)) : LocalSmall X H C F := by
  intro ε hε
  by_contra hn
  obtain ⟨I,hi,he⟩ := counterseq hn
  by_cases hh : ∀ᶠ i in atTop, ¬ P (I i)
  · obtain ⟨i,hh'⟩ := (h₂ I hi hh ε hε).exists
    exact he i hh'
  obtain ⟨J,hj,hg⟩ := counterseq hh
  obtain ⟨i,hh'⟩ := (h₁ (I ∘ J) (hi.comp hj) (fun i => not_not.mp (hg i)) ε hε).exists
  exact he (J i) hh'

theorem LocalSmall.conductors {k : ℕ} (c : ℕ → Fin k → Candidate)
    (hb : ∀ I : ℕ → ℕ, Tendsto I atTop atTop →
      ∀ B : ℝ, (∀ i j, ((c (I i) j).q : ℝ) ≤ B) →
      LocalSmall (X ∘ I) (H ∘ I) C (F ∘ I))
    (he : ∀ I : ℕ → ℕ, Tendsto I atTop atTop → conductorsEscape (c ∘ I) →
      LocalSmall (X ∘ I) (H ∘ I) C (F ∘ I)) : LocalSmall X H C F := by
  intro ε hε
  by_contra hn
  obtain ⟨I,hi,hh⟩ := counterseq hn
  by_cases hc : conductorsEscape (c ∘ I)
  · obtain ⟨i,hr⟩ := (he I hi hc ε hε).exists
    exact hh i hr
  unfold conductorsEscape at hc
  obtain ⟨B,hB⟩ := not_forall.mp hc
  obtain ⟨J,hj,hg⟩ := counterseq hB
  obtain ⟨i,hr⟩ := (hb (I ∘ J) (hi.comp hj) B
    (fun i j => le_of_not_gt fun e => hg i ⟨j,e⟩) ε hε).exists
  exact hh (J i) hr

end
end AffineElliott
end
