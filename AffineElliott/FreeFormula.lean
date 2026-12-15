module

public import AffineElliott.CommonSplit
public import AffineElliott.AsymptoticFormula

/-! # The free-cutoff formula, uniform over all real subintervals -/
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

theorem common_uniform (hG : FreeAssumption k) (ha : Forms a b) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (hK : 1 ≤ K) (hδ : 0 < δ) (d : ℕ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x : ℝ, ∀ s : Fin (k+1) → GeneralSite,
      FreeRange s x α R → ∀ c, SystemFit (beta a b) s c x K → ∀ w, Weight M w →
      globalGowers (d+1) (fun n => markedRow a b s w n -
        modelRow a b x 1 (commonSites x α s c) c w n) x < δ := by
  by_contra! hn
  choose X s hs e ht w hw he using fun i : ℕ => hn (i+1) (by simp)
  have ht' : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hX : Tendsto X atTop atTop := tendsto_atTop_mono
    (fun i => (hs i).1.trans (hs i).2.1) ht'
  have hs' : FreeSites X s α := fun R =>
    (ht'.eventually_ge_atTop R).mono fun i hi => (hs i).lower hi
  obtain ⟨i,hi⟩ := ((common_replacement hG ha hM hα hu hK hX hs' hw
    (Eventually.of_forall ht) d).bound hδ).exists
  exact hi.not_ge (he i)

theorem CubeSmall.interval {Y : ℝ} {V : ℕ → ℂ} {I : Finset ℕ} (hy : 4 ≤ Y)
    (hb : ∀ n, ‖V n‖ ≤ 2) (hi : InScale Y I) (hδ : 0 < δ)
    (h : globalGowers 2 V Y < cutLevel 0 (δ/2)) :
    ‖∑ n ∈ I, V n‖ ≤ δ*Y := by
  by_contra! he
  exact h.not_ge (global_from_twist_two (p:=0) hy hi hδ hb (by simp)
    (by simpa [polyTwist,turn] using he.le))

theorem free_cells (hG : FreeAssumption k) (ha : Forms a b) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x : ℝ, ∀ s : Fin (k+1) → GeneralSite,
      FreeRange s x α R → ∀ c, SystemFit (beta a b) s c x K → ∀ w, Weight M w →
      ∀ I : Finset ℕ, InScale x I →
      ‖joint a b (fun j => (s j).value) w I -
        generalFactor a b M x 1 (commonSites x α s c) c w *
          cellIntegral (logPhase a b (fun j => (c j).t)) I‖ ≤ δ*x := by
  have hD : 1 ≤ ((k+1:ℕ):ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  obtain ⟨B,hB,h⟩ := common_uniform hG ha hM hα hu hK
    (cutLevel_pos 0 (half_pos (half_pos hδ))) 1
  obtain ⟨Y,hY⟩ := eventually_atTop.mp ((eventually_ge_atTop (4:ℝ)).and
    ((tendsto_log_atTop.eventually_ge_atTop 1).and ((system_box ha hK).and
      (general_model_asymptotic ha hM zero_lt_one le_rfl hD (half_pos hδ)))))
  refine ⟨max B Y,hB.trans (le_max_left ..),?_⟩
  intro x s hs c ht w hw I hi
  have hx := hs.1.trans hs.2.1
  obtain ⟨hx',hl,hc,hf⟩ := hY _ ((le_max_right ..).trans hx)
  have hp : 0 < x := by linarith
  have ha' := common_admissible hp α s c
  have hh := CubeSmall.interval hx' (I:=I) (V:=fun n =>
    markedRow a b s w n - modelRow a b x 1 (commonSites x α s c) c w n)
    (fun n => (norm_sub_le _ _).trans ((add_le_add (markedRow_bound hw a b n)
      (modelRow_bound hw hp zero_lt_one hl ha' c a b n)).trans_eq (by norm_num))) hi
    (half_pos hδ) (h x s (hs.lower (le_max_left ..)) c ht w hw)
  rw [sum_sub_distrib] at hh
  have he := hf _ c ha' (hc s c ht) w hw I hi
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hh he).trans_eq (by ring))

/-- Equation (formula) with the individual splitting points of Section 8.
The period used to evaluate the arithmetic mean includes all relevant primes. -/
theorem free_formula (hG : FreeAssumption k) (ha : Forms a b) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x : ℝ, ∀ s : Fin (k+1) → GeneralSite,
      FreeRange s x α R → ∀ c, SystemFit (beta a b) s c x K → ∀ w, Weight M w →
      ∀ u v : ℝ, x ≤ u → u ≤ v → v ≤ 2*x → ∀ I : Finset ℕ, IntervalPoints u v I →
      ‖joint a b (fun j => (s j).value) w I / (x:ℂ) -
        freeFactor a b M x α s c w *
        ((∫ y in u..v, wave (logPhase a b (fun j => (c j).t)) y) / (x:ℂ))‖ ≤ δ := by
  have hD : 1 ≤ ((k+1:ℕ):ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  obtain ⟨B,hB,h⟩ := free_cells hG ha hM hα hu hK (half_pos hδ)
  obtain ⟨Y,hY⟩ := eventually_atTop.mp ((eventually_ge_atTop (4/δ)).and
    ((tendsto_log_atTop.eventually_ge_atTop 1).and ((system_box ha hK).and
      (generalFactor_bound ha hM zero_lt_one hD))))
  refine ⟨max B Y,hB.trans (le_max_left ..),?_⟩
  intro x s hs c ht w hw u v hl huv hr I hi
  have hx := hs.1.trans hs.2.1
  obtain ⟨hh,hlog,hc,hf⟩ := hY _ ((le_max_right ..).trans hx)
  have hp := zero_lt_one.trans_le (hB.trans ((le_max_left ..).trans hx))
  have ha' := common_admissible hp α s c
  have hg := h x s (hs.lower (le_max_left ..)) c ht w hw I (hi.inScale hl hr)
  have h₁ := cell_endpoints (logPhase_measurable a b (fun j => (c j).t)) hp.le hl hr huv hi
  have h₂ := hf _ c ha' (hc s c ht) w hw
  rw [← common_factor hs hu (hB.trans (le_max_left ..)) hlog,← mul_div_assoc,← sub_div,
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hg ?_).trans
    (show δ/2*x + 2 ≤ δ*x by linarith [(div_le_iff₀ hδ).mp hh]))
  rw [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h₂).trans h₁

end
end AffineElliott
end
