module

public import AffineElliott.Corrections
public import AffineElliott.Replacement

/-! # From a large observed correlation to a large unscaled model sum -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {s : Fin k → PhaseSite} {c : Fin k → Candidate} {w : ℕ → ℂ} {I : Finset ℕ}
    {X z α δ : ℝ}

theorem InScale.card_le (hX : 1 ≤ X) (hI : InScale X I) : (I.card:ℝ) ≤ 2*X := by
  have hs : I ⊆ Ioc 0 ⌊2*X⌋₊ := by
    intro n hn
    exact mem_Ioc.mpr ⟨by exact_mod_cast hX.trans (hI.2 n hn).1,Nat.le_floor (hI.2 n hn).2⟩
  have he : I.card ≤ ⌊2*X⌋₊ := by simpa using card_le_card hs
  exact (Nat.cast_le.mpr he).trans (Nat.floor_le (by linarith))

theorem positivePart_bound {f : ℕ → ℂ} (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (n : ℕ) :
    ‖positivePart f n‖ ≤ 1 := by
  by_cases h : n = 0
  · simp [positivePart,h]
  rw [positivePart,ite_eq_right h]
  exact hf _ (Nat.pos_of_ne_zero h)

theorem joint_card (a : Fin k → ℕ) (b : Fin k → ℤ) (hw : Weight M w)
    {F : Fin k → ℕ → ℂ} (hf : ∀ i n, ‖F i n‖ ≤ 1) (I : Finset ℕ) :
    ‖joint a b F w I‖ ≤ I.card := by
  apply (norm_sum_le _ _).trans
  refine (sum_le_card_nsmul _ _ 1 ?_).trans_eq (by simp)
  intro n _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw.2 n)).trans
    (prod_unit_bound (fun j _ => hf j _))

/-- Discrete sum of the completely multiplicative models, without the amplitudes. -/
def rawModel (a : Fin k → ℕ) (b : Fin k → ℤ) (s : Fin k → PhaseSite)
    (c : Fin k → Candidate) (z : ℝ) (w : ℕ → ℂ) (I : Finset ℕ) :=
  joint a b (fun j => positivePart ((s j).model z (c j).H)) w I

def Candidate.inBox (c : Candidate) (X D : ℝ) :=
  (c.q:ℝ) ≤ (log X)^D ∧ |c.t| ≤ X^D

theorem model_factors (hx : 1 ≤ X) (hw : Weight M w) (hI : InScale X I)
    (hl : δ*X ≤ ‖modelJoint a b X α s c w I‖) :
    δ*X ≤ ‖rawModel a b s c (splitScale X α) w I‖ ∧
    ∀ i, δ/2 ≤ ‖(s i).amplitude X (splitScale X α) (c i).H‖ := by
  let m := fun j => (s j).amplitude X (splitScale X α) (c j).H
  have he (j) : ‖m j‖ ≤ 1 := (s j).amplitude_disk _ _ (c j).phase
  have hx' := zero_lt_one.trans_le hx
  have hb : ‖rawModel a b s c (splitScale X α) w I‖ ≤ 2*X :=
    (joint_card a b hw (fun i =>
      positivePart_bound ((s i).model_phase _ (c i).phase).1.2.1) I).trans (hI.card_le hx)
  rw [modelJoint,norm_mul] at hl
  refine ⟨hl.trans (mul_le_of_le_one_left (norm_nonneg _) (prod_unit_bound (fun j _ => he j))),?_⟩
  intro i
  have ht : ‖∏ j, m j‖ ≤ ‖m i‖ := by
    rw [← prod_erase_mul _ _ (mem_univ i),norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (prod_unit_bound (fun j _ => he j))
  have h := hl.trans (mul_le_mul ht hb (norm_nonneg _) (norm_nonneg _))
  change δ/2 ≤ ‖m i‖
  apply le_of_mul_le_mul_right _ hx'
  linarith only [h]

/-- The extracted amplitudes are bounded away from zero at all sites,
with no hypothesis about the asymptotic formula or the real phase. -/
theorem large_model (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hδ : 0 < δ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ X : ℝ in atTop, ∀ r : PhaseInstance a b M α δ X,
      ∃ c : Fin k → Candidate, (∀ i, (c i).fits (r.site i) X D (fitCost α)) ∧
      δ/2*X ≤ ‖rawModel a b r.site c (splitScale X α) r.w r.I‖ ∧
      ∀ i, δ/4 ≤ ‖(r.site i).amplitude X (splitScale X α) (c i).H‖ := by
  obtain ⟨D,hD,he⟩ := weak_phase_inverse hGRH ha hM hα hδ
    (show 0 < fitCost α by unfold fitCost; positivity)
  refine ⟨D,hD,?_⟩
  filter_upwards [he,phase_replacement_uniform hGRH ha hM hα hu hD (half_pos hδ),
    eventually_ge_atTop 1] with X hf hr hx r
  choose c hc using (fun i => hasFit_iff.mp (hf r i))
  have hv := hr r.site c r.admissible hc r.w r.periodic r.I r.interval
  have hl := r.large.trans ((norm_le_norm_sub_add _ _).trans (add_le_add_left hv _))
  obtain ⟨h₁,h₂⟩ := model_factors hx r.periodic r.interval
    (show δ/2*X ≤ ‖modelJoint a b X α r.site c r.w r.I‖ by linarith only [hl])
  exact ⟨c,hc,h₁,fun i => (by linarith : δ/4 ≤ δ/2/2).trans (h₂ i)⟩

end
end AffineElliott
end
