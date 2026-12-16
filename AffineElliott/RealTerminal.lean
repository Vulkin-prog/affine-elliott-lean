module

public import AffineElliott.RoundSaving

/-! # Lemma 10.2 with all band starts and lengths real -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Ladder Chowla.Levels.Band
open Chowla.Law (mem_primes)
variable {x z p q h a b B C E δ η : ℝ} {S : Finset ℕ} {k m j : ℕ}

open Rounding ErdosGRH

def RealRow (x z : ℝ) (σ : Signal) (a b B C : ℝ) (j k m : ℕ) (η : ℝ) : Prop :=
  ∀ p q h S, RealParameters x z p q h S a b B C →
    sliding σ z S (band q) j k m h (p^η) ≤ 1/p^η

theorem room_uniform (ha : 0 < a) (B C E : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ z : ℝ, 1 < z → |log z - log x| ≤ E*(R x)^2 → Room x z a B C := by
  by_contra! hf
  have bad (i : ℕ) : ∃ x z : ℝ, i ≤ x ∧ 1 < z ∧ |log z - log x| ≤ E*(R x)^2 ∧
      ¬ Room x z a B C := by
    obtain ⟨x,⟨z,hz,hc,h⟩,hx⟩ := (hf.and_eventually (eventually_ge_atTop (i:ℝ))).exists
    exact ⟨x,z,hx,hz,hc,h⟩
  choose X Z h using bad
  have hx := tendsto_atTop_mono (fun i => (h i).1) tendsto_natCast_atTop_atTop
  have hn : Near X Z E := Eventually.of_forall fun i => ⟨(h i).2.1,(h i).2.2.1⟩
  obtain ⟨i,hi⟩ := (room hx hn ha B C).exists
  exact (h i).2.2.2 hi

/-- One row and one twist range suffice, uniformly over all real scales. -/
theorem finite_real (hGRH : DirichletLNonvanishingRightOfHalf)
    {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) (ha : 0 < a) (hb : 1000000 ≤ b)
    (hB : b ≤ B) (hC : 0 < C) (E : ℝ) (j k m : ℕ) :
    ∃ A η : ℝ, 2 ≤ A ∧ 0 < η ∧ η ≤ 1/A ∧ ∀ᶠ x : ℝ in atTop, ∀ σ : Signal,
      RowPrimes x σ γ → RowTwists x σ A c →
      ∀ z : ℝ, 1 < z → |log z - log x| ≤ E*(R x)^2 →
        RealRow x z σ a b B C j k m η := by
  obtain ⟨A,δ,hA,hd,he,hh⟩ := finite_malcev hGRH hγ hc (half_pos ha) hb
    (by linarith : b ≤ B+1) (add_pos hC stretch_pos) E j k m
  have hη := exponent_pos hd
  refine ⟨A,exponent δ,hA,hη,le_trans ?_ he,?_⟩
  · unfold exponent
    linarith [min_le_left δ 1]
  have hlarge := (tendsto_rpow_atTop hη).comp ((tendsto_rpow_atTop ha).comp tendsto_log_atTop)
  filter_upwards [hh,room_uniform ha B C E,hlarge.eventually_ge_atTop (exp 1),
    hlarge.eventually_ge_atTop (threshold j)] with x hi hr ht hl
  intro σ hp htw z hz hn p q h S w
  have t := hr z hz hn
  have hge : ((log x)^a)^exponent δ ≤ p^exponent δ :=
    rpow_le_rpow (rpow_nonneg (by linarith [t.outer]) _) w.lowerP hη.le
  exact rounded t w hd hb hB (ht.trans hge) (hl.trans hge) σ (hi σ hp htw z hz hn)

theorem uniform_real (hGRH : DirichletLNonvanishingRightOfHalf)
    {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) (ha : 0 < a) (hb : 1000000 ≤ b)
    (hB : b ≤ B) (hC : 0 < C) (E : ℝ) (j k m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (X Z : ℕ → ℝ) (σ : ℕ → Signal), Tendsto X atTop atTop →
      PrimeAction X σ γ → TwistSavings X σ c → Near X Z E →
      ∀ᶠ i in atTop, RealRow (X i) (Z i) (σ i) a b B C j k m η := by
  obtain ⟨A,η,hA,hη,_,hw⟩ := finite_real hGRH hγ (half_pos hc) ha hb hB hC E j k m
  refine ⟨η,hη,?_⟩
  intro X Z σ hx hp ht hn
  filter_upwards [hx.eventually hw,hp,rows_of_twistSavings hx hc ht (by linarith : 1 ≤ A),hn]
    with i hi hp' ht' hz
  exact hi (σ i) hp' ht' (Z i) hz.1 hz.2

/-- Lemma 10.2. The arbitrary real polynomials, groups and periodic multipliers
are under the supremum at each start. The base, band starts and length are real.
The exponent is chosen before those parameters and the subset of primes. -/
theorem terminal_real (hGRH : DirichletLNonvanishingRightOfHalf)
    {X Z : ℕ → ℝ} {σ : ℕ → Signal} (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C) (j k m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, ∀ (p q h : ℝ) (S : Finset ℕ),
      RealParameters (X i) (Z i) p q h S a b B C →
      sliding (σ i) (Z i) S (band q) j k m h (p^η) ≤ 1/p^η := by
  obtain ⟨hx,⟨γ,hγ,hp⟩,c,hc,ht⟩ := hs
  obtain ⟨η,hη,hw⟩ := uniform_real hGRH hγ hc ha hb hB hC E j k m
  exact ⟨η,hη,hw X Z σ hx hp ht hn⟩

end LastBlock

end
end AffineElliott
end
