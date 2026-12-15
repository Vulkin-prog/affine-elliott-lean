module

public import AffineElliott.ShortTransfer
public import AffineElliott.PhaseReduction

/-! # From the estimates for real logarithmic phases to the model separation -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α X A ε z : ℝ} {I : Finset ℕ}

theorem logWave_integer (t : Fin k → ℝ) {n : ℕ} (hn : ∀ i, 0 < lin (a i) (b i) n) :
    wave (logPhase a b t) n = ∏ i, arch (t i) (lin (a i) (b i) n) := by
  rw [wave,logPhase,Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [arch,show (lin (a i) (b i) n:ℝ) = a i*(n:ℝ)+b i by exact_mod_cast lin_pos_eq (hn i)]

theorem Candidate.finite_match (c : Candidate) (s : PhaseSite) (hz : (c.q:ℝ) ≤ z) :
    MatchesAbove c.χ (c.finitePart s z) z := by
  have h := c.finite_phase s z
  refine ⟨h.1.disk,fun p hp he l => ?_⟩
  have hq : ¬p ∣ c.q := fun e => not_le.mpr he ((Nat.cast_le.mpr (Nat.le_of_dvd c.pos e)).trans hz)
  rw [h.1.pow hp.pos,Nat.cast_pow,map_pow]
  simp [Candidate.finitePart,extendedChar_prime _ hp,low_prime (c.error_phase s) z hp,
    hq,not_le.mpr he]

theorem model_wave (ha : Forms a b) (s : Fin k → PhaseSite) (c : Fin k → Candidate)
    (z : ℝ) (w : ℕ → ℂ) (hX : (formSize a b:ℝ) ≤ X) (hi : InScale X I) :
    rawModel a b s c z w I =
      joint a b (fun j => positivePart ((c j).finitePart (s j) z))
        (fun n => w n * wave (logPhase a b (fun j => (c j).t)) n) I := by
  refine sum_congr rfl fun n hn => ?_
  have hp (i) := (mem_Ioc.mp (lin_in_scale ha hX hi n hn i)).1
  simp only [logWave_integer _ hp,positivePart,fun i => (hp i).ne',ite_false,Candidate.assemble,prod_mul_distrib]
  ring

theorem model_asymptotic (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hs : LogShort a b) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : Fin k → PhaseSite) (c : Fin k → Candidate),
      (∀ i, (c i).inBox X A) → ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale X I →
      ‖rawModel a b s c (splitScale X α) w I - arithmeticMean a b M s c w (splitScale X α) *
        cellIntegral (logPhase a b (fun j => (c j).t)) I‖ ≤ ε * X := by
  obtain ⟨η,hη,h⟩ := hs A hA
  filter_upwards [h,short_transfer ha hM hu A hη hε,short_modulus hA hα,
    eventually_ge_atTop (formSize a b:ℝ),eventually_ge_atTop 1] with X hv he hl hx hx'
  intro s c hc w hw I hi
  let z := splitScale X α
  let t := fun i => (c i).t
  rw [model_wave ha s c _ w hx hi]
  exact he w _ hw (fun _ => (wave_norm _ _).le) I hi _
    ((cellIntegral_bound _ I).trans (hi.card_le hx')) (hv t (fun i => (hc i).2) I hi)
    _ (fun i => (c i).pos) (fun i => (hc i).1) _ _
    (fun i => (c i).finite_match (s i) (hl _ (c i).pos (hc i).1).1)
    _ (finiteMean_residue ha hM (modelLevel_pos (blockLevel_pos hM c) z) hw
      (fun j => (c j).finite_based (s j) z (candidate_dvd _ c j)))

theorem model_separation_of_real (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hs : LogShort a b) (hd : LogDecay a b) : ModelSeparation a b M α := by
  intro A hA δ hδ
  obtain ⟨R,hR,he⟩ := hd _ (half_pos hδ)
  refine ⟨R,hR,?_⟩
  filter_upwards [he,model_asymptotic ha hM hα hu hs hA (half_pos hδ),
    eventually_ge_atTop 1] with X hr hm hx
  intro s c hc w hw I hi hl
  let J := cellIntegral (logPhase a b (fun j => (c j).t)) I
  let H := arithmeticMean a b M s c w (splitScale X α)
  have h := hl.trans ((norm_le_norm_sub_add _ _).trans (add_le_add_left (hm s c hc w hw I hi) _))
  change δ * X ≤ δ/2 * X + ‖H * J‖ at h
  rw [norm_mul] at h
  have h₁ : δ/2 * X ≤ ‖H‖ * ‖J‖ := by linarith
  refine ⟨hr _ _ hi (h₁.trans (mul_le_of_le_one_left (norm_nonneg _)
    (arithmetic_bound ha hM hw s c _))),?_⟩
  have h₂ : ‖J‖ ≤ 2*X := (cellIntegral_bound _ I).trans (hi.card_le hx)
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hx)
  change δ/4 * X ≤ ‖H‖ * X
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (norm_nonneg H)]

end
end AffineElliott
end
