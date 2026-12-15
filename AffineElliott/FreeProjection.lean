module

public import AffineElliott.FreeFormula

/-! # The contrapositive projection argument for the individual cutoffs -/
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

theorem free_no_factor (hG : FreeAssumption k) (ha : Forms a b) (_hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (hK : 1 ≤ K) (hX : Tendsto X atTop atTop)
    (hs : FreeSites X s α) (hw : ∀ i, Weight M (w i))
    (ht : ∀ᶠ i in atTop, SystemFit (beta a b) (s i) (e i) (X i) K)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hd : ∀ᶠ i in atTop, ¬Detected (X i) (L i) (markedRow a b (s i) (w i)))
    {Q : ℕ} (hQ : 0 < Q) (hm : M ∣ Q) {z : ℕ → ℕ → ℂ} (hz : ∀ᶠ i in atTop, Weight Q (z i)) :
    Tendsto (fun i => generalFactor a b Q (X i) 1 (commonSites (X i) α (s i) (e i))
      (e i) (fun n => w i n * z i n)) atTop (𝓝 0) := by
  obtain ⟨η,hη,hwin⟩ := log_window ha (zero_le_one.trans hK)
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let ρ := δ*η/3
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨R,_,hform⟩ := free_cells hG ha hQ hα hu hK hρ
  have hlim : Tendsto (fun i => (Q:ℝ)/L i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hL
  filter_upwards [hX.eventually hwin,hX.eventually_gt_atTop 0,hs R,ht,hd,hz,
    hL.eventually_ge_atTop Q,hlim.eventually_le_const hρ]
      with i hi hx hsi hti hdi hzi hki hli
  obtain ⟨J,hJ,hj⟩ := hi _ hti.1
  let g := fun n => w i n * z i n
  let F := generalFactor a b Q (X i) 1 (commonSites (X i) α (s i) (e i)) (e i) g
  let L := cellIntegral (logPhase a b (fun j => (e i j).t)) J
  let U := joint a b (fun j => (s i j).value) g J
  have h₁ : ‖U - F*L‖ ≤ ρ * X i :=
    hform _ _ hsi _ hti g (((hw i).enlarge hm).mul hzi) J hJ
  have h₂ : ‖U‖ ≤ ρ * X i := by
    have hu' : U = ∑ n ∈ J, markedRow a b (s i) (w i) n * z i n := by
      unfold U joint markedRow siteRow g
      apply sum_congr rfl
      intro n _
      ring
    rw [hu']
    apply (no_detection_sum hdi hQ hki hzi hJ).trans
    rw [← mul_div_assoc,mul_comm, mul_div_assoc,mul_comm]
    exact mul_le_mul_of_nonneg_right hli hx.le
  rw [dist_zero_right]
  apply lt_of_mul_lt_mul_right _ (mul_pos hη hx).le
  change ‖F‖ * _ < _
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hj (norm_nonneg _))
  change ‖F‖ * ‖L‖ < _
  rw [← norm_mul]
  have h₃ := (norm_le_norm_sub_add (F*L) U)
  rw [norm_sub_rev] at h₃
  dsimp [ρ] at h₁ h₂
  linarith only [h₁,h₂,h₃,mul_pos hδ (mul_pos hη hx)]

theorem free_no_choice (hG : FreeAssumption k) (ha : Forms a b) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (hK : 1 ≤ K) (hX : Tendsto X atTop atTop)
    (hs : FreeSites X s α) (hw : ∀ i, Weight M (w i))
    (ht : ∀ᶠ i in atTop, SystemFit (beta a b) (s i) (e i) (X i) K)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hd : ∀ᶠ i in atTop, ¬Detected (X i) (L i) (markedRow a b (s i) (w i))) :
    ∃ W : ℕ → ℕ, Tendsto W atTop atTop ∧
      (∀ᶠ i in atTop, W i ≤ splitScale (X i) 1 ∧ ∀ j, (e i j).q ≤ W i) ∧
      ∀ᶠ i in atTop, capTestCost a b (X i) 1 M (W i)
        (commonSites (X i) α (s i) (e i)) (e i) (w i) ≤ 1/((W i:ℝ)+1) := by
  let P := fun (m i : ℕ) => ((m:ℝ) ≤ splitScale (X i) 1 ∧ ∀ j, (e i j).q ≤ m) ∧
      capTestCost a b (X i) 1 M m (commonSites (X i) α (s i) (e i)) (e i) (w i) ≤ 1/((m:ℝ)+1)
  suffices hp : ∀ᶠ m in atTop, ∀ᶠ i in atTop, P m i by
    obtain ⟨W,hW,hh⟩ := slow_selection hp
    exact ⟨W,hW,hh.mono fun _ hi => hi.1,hh.mono fun _ hi => hi.2⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop K] with m hm
  let z := fun i n => conj (capRow a b M m m (commonSites (X i) α (s i) (e i)) (e i) (w i) n)
  have hqm : ∀ᶠ i in atTop, ∀ j, (e i j).q ≤ m :=
    ht.mono fun i hi j => Nat.cast_le (α:=ℝ) |>.mp ((hi.2 j).1.trans hm)
  have hz : ∀ᶠ i in atTop, Weight (capModulus M m m) (z i) :=
    hqm.mono fun i hi => (capRow_weight a b m (s:=commonSites (X i) α (s i) (e i)) (hw i) hi).conjugate
  have ht' := free_no_factor hG ha hM hα hu hK hX hs hw ht hL hd
    (capModulus_pos hM m m) (dvd_mul_right _ _) hz
  have h₁ : Tendsto (fun i => 4*(capModulus (capModulus M m m) m m:ℝ)/X i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hX
  have h₂ : Tendsto (fun i => capTestCost a b (X i) 1 M m (commonSites (X i) α (s i) (e i)) (e i) (w i)) atTop (𝓝 0) := by
    have h := h₁.add (ht'.norm.const_mul 2)
    rw [norm_zero,mul_zero,add_zero] at h
    exact h
  filter_upwards [hqm,((split_grows zero_lt_one).comp hX).eventually_ge_atTop m,
    h₂.eventually_le_const (by positivity : 0 < 1/((m:ℝ)+1))] with i hi hi' hi''
  exact ⟨⟨hi',hi⟩,hi''⟩

end
end AffineElliott
end
