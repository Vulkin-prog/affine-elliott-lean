module

public import AffineElliott.SampleNormalize

/-! # Proposition 2.2 for shifts with a variable periodic weight and variable intervals -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- Eventually exact, separately for each fixed positive dilation.
Neither the array nor the phases need to converge. -/
def FixedDilations (f ω : ℕ → ℕ → ℂ) :=
  ∀ d : ℕ, 0 < d → ∀ᶠ k in atTop,
    ‖ω k d‖ = 1 ∧ ∀ n, 0 < n → f k (d*n) = ω k d * f k n

variable {s C M Q : ℕ} {U V τ : ℝ} {A : Finset ℕ} {h : Fin s → ℤ}
    {X : ℕ → ℝ} {l r : ℕ → ℕ} {w f ω : ℕ → ℕ → ℂ}
    {F ψ : ℕ → Fin s → ℕ → ℂ}

theorem dilation_list (hf : FixedDilations f ω) (hA : ∀ d ∈ A, 0 < d) :
    ∀ᶠ k in atTop, ExactAt A (f k) (ω k) :=
  (eventually_all_finset A).mpr fun d hd => hf d (hA d hd)

theorem reference_small (hX : Tendsto X atTop atTop) (hf : ∀ k n, ‖f k n‖ ≤ 1)
    (hm : PrefixMoments X f) (hM : 0 < M) (hw : ∀ k, Weight M (w k))
    (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) (hτ : 0 ≤ τ)
    (h : Fin s → ℤ) (C : ℕ) (l r : ℕ → ℕ) (φ : ℕ → ℕ → ℂ) (U V : ℝ) :
    negligible X (fun k =>
      refSum A C Q U V τ h ⌊X k⌋₊ (l k) (r k) (w k) (f k) (φ k)) := by
  exact public_reference hX hf hm (queryPeriod_pos Q hM) hτ
    (sampleWidth C Q) (Q * #A * 2 + 1) (fun k => queryCuts A Q (l k) (r k))
    (fun k => queryCuts_size _ _ _ _) (fun k => queries A U V (l k) (r k))
    (sites h C Q) (fun k => coefficient (w k) (φ k))
    (fun k _ _ hp _ hi => coefficient_free hQ hA hp (hw k) (φ k) hi)

theorem shifted_real (hX : Tendsto X atTop atTop) (hf : ∀ k n, ‖f k n‖ ≤ 1)
    (hm : PrefixMoments X f) (hM : 0 < M) (hw : ∀ k, Weight M (w k))
    (he : FixedDilations f ω) (hF : ∀ k j n, ‖F k j n‖ ≤ 1)
    (he' : ∀ j, FixedDilations (fun k => F k j) (fun k => ψ k j))
    (hn : ∀ j, h j ≠ 0) (hh : ∀ j, (h j).natAbs ≤ C)
    (hr : ∀ᶠ k in atTop, SampleRange h C ⌊X k⌋₊ (l k) (r k))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, (∑ n ∈ Ioc (l k) (r k), shiftEntry h (f k) (F k) (w k) n).re ≤ ε * X k := by
  let η := ε / sampleFactor s C
  have hη : 0 < η := div_pos hε (sampleFactor_pos _ _)
  obtain ⟨Q,A,U,V,ρ,τ,hQ,hs,hc⟩ := choose_sample s hη
  have hA := hs.1
  have ha : ∀ d ∈ A, 0 < d := fun d hd => hQ.trans_le (hA d hd).1
  have hw₀ : 0 < (#A:ℝ) := (mul_pos (Nat.cast_pos.mpr hQ) hs.2.1).trans_le (divMass_count hQ hA)
  have hρ := hc.2.2.1
  have hτ := hc.2.2.2.2.1
  have h₁ := reference_small hX hf hm hM hw hQ hA hτ.le h C l r
    (fun k => jointPhase (ω k) (ψ k)) U V
  have h₂ : ∀ᶠ k in atTop, ∀ j, ExactAt A (F k j) (ψ k j) :=
    eventually_all.mpr (fun j => dilation_list (he' j) ha)
  filter_upwards [hX.eventually (budgets_eventually hQ hη hs C),hr,dilation_list he ha,h₂,
      h₁ (η*(τ*ρ^s*Q*#A)) (by positivity),
      (tendsto_nat_floor_atTop.comp hX).eventually_ge_atTop 1] with k hb hk hk₁ hk₂ ht hp
  have heq : ε = sampleFactor s C * η := (mul_div_cancel₀ _ (sampleFactor_pos _ _).ne').symm
  rw [heq]
  exact sample_normalize hQ hw₀ hη hc (sampleMass_nonneg _ _ _ _) hb.1 hb.2
    ((le_abs_self _).trans ht) (sample_estimate hQ hA hn hh hp hk (hw k) (hf k) (hF k)
      hk₁ hk₂ hρ hc.2.2.2.1 hτ hc.1 hc.2.1)

/-- Rotating a whole word is allowed at each scale. -/
def rotateToReal (z : ℂ) := conj z / (‖z‖:ℂ)

theorem rotate_norm (z : ℂ) : ‖rotateToReal z‖ ≤ 1 := by
  rw [rotateToReal,norm_div,RCLike.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact div_self_le_one _

theorem rotate_re (z : ℂ) : (rotateToReal z * z).re = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [rotateToReal,div_mul_eq_mul_div,mul_comm,Complex.mul_conj',sq,
    mul_div_cancel_right₀ _ hn,Complex.ofReal_re]

theorem rotate_weight (z : ℂ) {g : ℕ → ℂ} (hw : Weight M g) :
    Weight M (fun n => rotateToReal z * g n) := by
  refine ⟨fun n => congrArg (rotateToReal z * ·) (hw.1 n),fun n => ?_⟩
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (rotate_norm _)).trans (hw.2 _)

/-- The shift version needs only mixed prefix moments and eventual exact
dilations. All shifts except the distinguished zero may coincide. -/
theorem shifted_sampling (hX : Tendsto X atTop atTop) (hf : ∀ k n, ‖f k n‖ ≤ 1)
    (hm : PrefixMoments X f) (hM : 0 < M) (hw : ∀ k, Weight M (w k))
    (he : FixedDilations f ω) (hF : ∀ k j n, ‖F k j n‖ ≤ 1)
    (he' : ∀ j, FixedDilations (fun k => F k j) (fun k => ψ k j))
    (hn : ∀ j, h j ≠ 0) (hh : ∀ j, (h j).natAbs ≤ C)
    (hr : ∀ᶠ k in atTop, SampleRange h C ⌊X k⌋₊ (l k) (r k)) :
    negligible X (fun k => ∑ n ∈ Ioc (l k) (r k), shiftEntry h (f k) (F k) (w k) n) := by
  let z := fun k => ∑ n ∈ Ioc (l k) (r k), shiftEntry h (f k) (F k) (w k) n
  let W := fun k n => rotateToReal (z k) * w k n
  have hW (k) : Weight M (W k) := rotate_weight (z k) (hw k)
  intro ε hε
  filter_upwards [shifted_real hX hf hm hM hW he hF he' hn hh hr hε] with k hk
  have heq : (∑ n ∈ Ioc (l k) (r k), shiftEntry h (f k) (F k) (W k) n) =
      rotateToReal (z k) * z k := by
    unfold W z
    rw [mul_sum]
    refine sum_congr rfl (fun n _ => ?_)
    unfold shiftEntry
    ring
  rwa [heq,rotate_re] at hk

end
end AffineElliott
end
