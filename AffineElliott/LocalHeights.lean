module

public import AffineElliott.ProfileSelection

/-! # The sharp simultaneous height bound in the local inverse theorem -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ B : ℝ}

theorem local_frequency_bound (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (C : ℝ) (d : ℕ) (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Y : ℝ) (H : ℕ), K ≤ Y → K ≤ H → (H:ℝ) ≤ 2*Y →
      ∀ s : Fin k → GeneralSite, (∀ j, (s j).admissible Y α) →
      ∀ w : ℕ → ℂ, Weight M w →
        δ*Y ≤ maxTotal Y H C (blockGowers (d+1) (markedRow a b s w)) →
        ∀ c : Fin k → Candidate, (∀ j, CoarseFit (s j) (c j) Y B) →
          localFrequency (beta a b) (fun j => (c j).t) Y H (d+1) ≤ K := by
  by_contra hf
  let K := fun i : ℕ => (i:ℝ)+1
  have hK : Tendsto K atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have bad (i : ℕ) : ∃ (Y : ℝ) (H : ℕ), K i ≤ Y ∧ K i ≤ H ∧ (H:ℝ) ≤ 2*Y ∧
      ∃ s : Fin k → GeneralSite, (∀ j, (s j).admissible Y α) ∧
      ∃ w : ℕ → ℂ, Weight M w ∧
        δ*Y ≤ maxTotal Y H C (blockGowers (d+1) (markedRow a b s w)) ∧
        ∃ c : Fin k → Candidate, (∀ j, CoarseFit (s j) (c j) Y B) ∧
          K i < localFrequency (beta a b) (fun j => (c j).t) Y H (d+1) := by
    by_contra! hn
    exact hf ⟨K i,by simp [K],hn⟩
  choose X H hX hH hh s hs w hw hlarge c hc ht using bad
  have hx := tendsto_atTop_mono hX hK
  have hh' : Tendsto H atTop atTop := tendsto_atTop_mono (fun i => by
    have hi : (i:ℝ) ≤ H i := le_trans (by simp [K]) (hH i)
    exact_mod_cast hi) tendsto_id
  have hfit := coarse_matches hB (show 0 < fitCost α/4 from div_pos (fitCost_pos hα) (by norm_num))
    hx (Eventually.of_forall hc)
  have hsmall := local_high hGRH ha hM hα hu hB (by linarith [fitCost_pos hα])
    hx hh' (Eventually.of_forall hh) hw (Eventually.of_forall hs) hfit
    (B:=B) (Eventually.of_forall fun i j => (hc i j).1)
    (d:=d) (tendsto_atTop_mono (fun i => (ht i).le) hK) C
  obtain ⟨i,hi,hpos⟩ := ((hsmall (δ/2) (by positivity)).and (hx.eventually_gt_atTop 0)).exists
  have he := (hlarge i).trans ((le_abs_self _).trans hi)
  exact (not_le.mpr (mul_lt_mul_of_pos_right (half_lt_self hδ) hpos)) he

def LocalFit (v : Fin k → ℝ) (s : Fin k → GeneralSite) (c : Fin k → Candidate)
    (Y : ℝ) (H r : ℕ) (K : ℝ) :=
  (∀ j, ((c j).q:ℝ) ≤ K ∧ distSq (s j).f (twist (c j).χ (c j).t) (s j).cutoff ≤ K) ∧
  Resonance v (fun j => (c j).t) Y (K*(Y/H)^r) ∧
  ∀ j, |(c j).t| ≤ K * Y^(k-1) * (Y/H)^r

/-- The first assertion of Theorem 7.2. Both scales have a common
threshold. The constant is uniform in the sites, tests and periodic weight. -/
theorem local_inverse (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (C : ℝ) (d : ℕ) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Y : ℝ) (H : ℕ), K ≤ Y → K ≤ H → H ≤ (closedDyad Y).card →
      ∀ s : Fin k → GeneralSite, (∀ j, (s j).admissible Y α) →
      ∀ w : ℕ → ℂ, Weight M w →
        δ*Y ≤ maxTotal Y H C (blockGowers (d+1) (markedRow a b s w)) →
        ∃ c : Fin k → Candidate, LocalFit (beta a b) s c Y H (d+1) K := by
  obtain ⟨B,hB,hc⟩ := local_capture hGRH ha hM hα hu C d hδ
  obtain ⟨D,hD,ht⟩ := local_frequency_bound hGRH ha hM hα hu C d hδ hB
  let v := beta a b
  let K := max B (amplification v * D)
  have h₁ : B ≤ K := le_max_left _ _
  have h₂ : amplification v * D ≤ K := le_max_right _ _
  have h₃ : D ≤ K := (le_mul_of_one_le_left (zero_le_one.trans hD) (amplification_ge v)).trans h₂
  have hK := hB.trans h₁
  refine ⟨K,hK,?_⟩
  intro Y H hx hh hH s hs w hw he
  have hY := hK.trans hx
  have hY₀ := zero_lt_one.trans_le hY
  have hH₀ := zero_lt_one.trans_le (hK.trans hh)
  have hv := (Nat.cast_le (α:=ℝ) |>.mpr hH).trans (closedDyad_card hY)
  choose c hfit using hc Y H (h₁.trans hx) (h₁.trans hh) s hs w hw he
  have hf := ht Y H (h₃.trans hx) (h₃.trans hh) hv s hs w hw he c hfit
  let t := fun j => (c j).t
  have hsz : momentSize v t Y ≤ D * (Y/H)^(d+1) := by
    have hr : ((H:ℝ)/Y)^(d+1) * (Y/H)^(d+1) = 1 := by
      rw [← mul_pow,div_mul_div_cancel₀ hY₀.ne',div_self hH₀.ne',one_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ (Y/H)^(d+1)))
    rw [localFrequency,mul_assoc,hr,mul_one]
  refine ⟨c, fun j => ⟨(hfit j).1.trans h₁,(hfit j).2.2.trans h₁⟩,
    resonance_size hY₀ (hsz.trans (mul_le_mul_of_nonneg_right h₃ (by positivity))),?_⟩
  intro j
  have hp := zero_le_one.trans (amplification_ge v)
  apply (sized_heights ha.2.2 hY t j).trans
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsz hp)
    (by positivity : 0 ≤ Y^(k-1))).trans ?_
  rw [← mul_assoc,mul_right_comm]
  gcongr

end
end AffineElliott
end
