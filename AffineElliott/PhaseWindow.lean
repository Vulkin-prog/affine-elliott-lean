module

public import AffineElliott.FormulaCells
public import AffineElliott.PeriodicError
public import AffineElliott.LocalReplacement

/-! # A large cell integral and detection in a single residue class -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {I : Finset ℕ} {X U : ℝ} {φ f : ℝ → ℝ} {a m : ℕ}

theorem cell_large (hi : InScale X (Ico a (a+m))) (hm : 0 < m)
    (hf : Differentiates (Ico a (a+m)) φ f)
    (hu : ∀ t, Cells (Ico a (a+m)) t → |f t| ≤ U) (hU : U*m ≤ 1/2) :
    (m:ℝ)/2 ≤ ‖cellIntegral φ (Ico a (a+m))‖ := by
  have ha : a ∈ Ico a (a+m) := mem_Ico.mpr ⟨le_rfl,by omega⟩
  have hu₀ := (abs_nonneg _).trans (hu _ (cell_left ha))
  have h : ‖(∑ _n ∈ Ico a (a+m), wave φ a) - cellIntegral φ (Ico a (a+m))‖ ≤ (m:ℝ)/2 := by
    rw [cellIntegral,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    refine (sum_le_card_nsmul _ _ (1/2) fun n hn => ?_).trans_eq ?_
    · refine (norm_sub_le_norm_sub_add_norm_sub _ (wave φ n) _).trans
        (le_trans ?_ hU)
      apply le_trans (add_le_add le_rfl (cell_approx hi hn hf hu))
      rw [norm_sub_rev]
      have hl : (a:ℝ) ≤ n := Nat.cast_le.mpr (mem_Ico.mp hn).1
      apply (add_le_add (hf.wave_bound hi hu (cell_left ha) (cell_left hn) hl) le_rfl).trans
      have hn' : (n:ℝ)+1 ≤ (a:ℝ)+m := by
        exact_mod_cast (show n+1 ≤ a+m from (mem_Ico.mp hn).2)
      nlinarith only [mul_le_mul_of_nonneg_left hn' hu₀]
    · rw [nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left,mul_one_div]
  rw [sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul] at h
  have h' := (norm_sub_norm_le _ _).trans h
  rw [norm_mul,Complex.norm_natCast,wave_norm] at h'
  linarith

variable {k : ℕ} {u : Fin k → ℕ} {b : Fin k → ℤ} {v t : Fin k → ℝ} {B : ℝ}

theorem Resonance.total (hr : Resonance v t X B) (hx : 0 < X) :
    momentSize v t X ≤ k*B := by
  refine (sum_le_card_nsmul _ _ B fun l _ => (div_le_iff₀ (by positivity)).mpr (hr l)).trans_eq ?_
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem log_window (ha : Forms u b) (hB : 0 ≤ B) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℝ in atTop, ∀ t : Fin k → ℝ,
      Resonance (beta u b) t X B → ∃ I : Finset ℕ, InScale X I ∧
      η*X ≤ ‖cellIntegral (logPhase u b t) I‖ := by
  let v := beta u b
  let R := 2 + 2*slopeCost v 0 * (k*B)
  have hR : 2 ≤ R := le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) (slopeCost_nonneg _ _)) (by positivity))
  have hR' : 0 < R := by linarith
  refine ⟨1/(4*R),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*shiftRadius v),eventually_ge_atTop (2*R)] with X hx hx' t ht
  have hx'₀ : 1 ≤ X := by linarith
  have hx₀ := zero_lt_one.trans_le hx'₀
  let m := ⌊X/R⌋₊
  have hm : (m:ℝ) ≤ X/R := Nat.floor_le (by positivity)
  have hm' : X/R < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have h₁ : 2 ≤ X/R := (le_div_iff₀ hR').mpr hx'
  have h₂ : X/R ≤ X/2 := div_le_div_of_nonneg_left hx₀.le (by norm_num) hR
  have hm₀ : 0 < m := Nat.cast_pos (α:=ℝ) |>.mp (by linarith)
  let I := Ico ⌈X⌉₊ (⌈X⌉₊+m)
  have hi : InScale X I := by
    refine ⟨by rw [show I = Ico _ _ from rfl, coe_Ico]; exact Set.ordConnected_Ico,?_⟩
    intro n hn
    obtain ⟨hn,hn'⟩ := mem_Ico.mp hn
    have hn'' : (n:ℝ) < (⌈X⌉₊:ℝ)+m := by exact_mod_cast hn'
    exact ⟨Nat.ceil_le.mp hn,by linarith [Nat.ceil_lt_add_one hx₀.le]⟩
  have hf : Differentiates I (logPhase u b t) (logSlope v t 0) :=
    fun x h => logPhase_deriv ha t (translate_pos hx (h.bounds hi hx'₀).1)
  have hu : ∀ x, Cells I x → |logSlope v t 0 x| ≤ slopeCost v 0 * (k*B) / X := by
    intro x h
    refine (slope_upper ha.2.2 hx (h.bounds hi hx'₀).1 t 0).trans ?_
    rw [pow_one]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ht.total hx₀) (slopeCost_nonneg _ _)) hx₀.le
  refine ⟨I,hi,le_trans ?_ (cell_large hi hm₀ hf hu ?_)⟩
  · rw [one_div,inv_mul_eq_div,show X/(4*R) = X/R/4 by rw [mul_comm (4:ℝ),div_div]]
    linarith
  · rw [div_mul_eq_mul_div,div_le_iff₀ hx₀]
    have h₃ := (le_div_iff₀ hR').mp hm
    dsimp [R] at h₃
    linarith [Nat.cast_nonneg (α:=ℝ) m]

def Detected (Y K : ℝ) (V : ℕ → ℂ) :=
  ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ K ∧ ∃ r : ℕ, r < q ∧ ∃ J : Finset ℕ, InScale Y J ∧
    Y/K ≤ ‖∑ n ∈ J with n % q = r, V n‖

theorem Detected.enlarge {Y K D : ℝ} {V : ℕ → ℂ}
    (h : Detected Y K V) (hy : 0 ≤ Y) (hk : K ≤ D) :
    Detected Y D V := by
  obtain ⟨q,hq,hq',r,hr,J,hJ,he⟩ := h
  exact ⟨q,hq,hq'.trans hk,r,hr,J,hJ,
    (div_le_div_of_nonneg_left hy ((Nat.cast_pos.mpr hq).trans_le hq') hk).trans he⟩

theorem no_detection_sum {Y K : ℝ} {V w : ℕ → ℂ} {q : ℕ}
    (h : ¬Detected Y K V) (hq : 0 < q) (hq' : (q:ℝ) ≤ K)
    (hw : Weight q w) (hi : InScale Y I) :
    ‖∑ n ∈ I, V n * w n‖ ≤ q * (Y/K) := by
  have he : (∑ n ∈ I, V n * w n) = ∑ r ∈ range q, (∑ n ∈ I with n % q = r, V n) * w r := by
    simp only [sum_filter, sum_mul, ite_mul, zero_mul]
    rw [sum_comm (s:=range q)]
    apply sum_congr rfl
    intro n _
    rw [sum_ite_eq,ite_eq_left (mem_range.mpr (Nat.mod_lt n hq)),periodic_mod hw.1]
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (Y/K) fun r hr => ?_).trans_eq ?_)
  · rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hw.2 r)).trans (le_of_not_ge fun hn => ?_)
    exact h ⟨q,hq,hq',r,mem_range.mp hr,I,hi,hn⟩
  · rw [card_range,nsmul_eq_mul]

theorem Weight.mul {M : ℕ} {w w' : ℕ → ℂ} (hw : Weight M w) (hw' : Weight M w') :
    Weight M (fun n => w n * w' n) := by
  refine ⟨fun x => congrArg₂ (· * ·) (hw.1 x) (hw'.1 x),?_⟩
  intro n
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw.2 n)).trans (hw'.2 n)

theorem Weight.conjugate {M : ℕ} {w : ℕ → ℂ} (hw : Weight M w) :
    Weight M (fun n => conj (w n)) :=
  ⟨fun x => congrArg (starRingEnd ℂ) (hw.1 x),
   fun n => (Complex.norm_conj _).trans_le (hw.2 n)⟩

open ErdosGRH
variable {M Q : ℕ} {α A ε : ℝ}

/-- With bounded real moments, failure of all bounded-step progression
tests forces the main coefficient to vanish against every fixed period. -/
theorem no_detection_factor (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms u b) (hα : 0 < α) (hu : α ≤ 1)
    (hA : 1 ≤ A) (he : 2*ε < fitCost α)
    {X K : ℕ → ℝ} {s : ℕ → Fin k → GeneralSite} {c : ℕ → Fin k → Candidate}
    {w : ℕ → ℕ → ℂ} (hX : Tendsto X atTop atTop) (hK : Tendsto K atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A ε)
    (hB : 0 ≤ B)
    (ht : ∀ᶠ i in atTop, Resonance (beta u b) (fun j => (c i j).t) (X i) B)
    (hd : ∀ᶠ i in atTop, ¬Detected (X i) (K i) (markedRow u b (s i) (w i)))
    (hQ : 0 < Q) (hm : M ∣ Q) {z : ℕ → ℕ → ℂ} (hz : ∀ᶠ i in atTop, Weight Q (z i)) :
    Tendsto (fun i => generalFactor u b Q (X i) α (s i) (c i) (fun n => w i n * z i n))
      atTop (𝓝 0) := by
  obtain ⟨η,hη,hwin⟩ := log_window ha hB
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let ρ := δ*η/3
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hform := cell_formula hGRH ha hQ hα hu hA he hρ
  have hlim : Tendsto (fun i => (Q:ℝ)/K i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hK
  filter_upwards [hX.eventually hform,hX.eventually hwin,hX.eventually_gt_atTop 0,hs,hc,
    ht,hd,hz,hK.eventually_ge_atTop Q,hlim.eventually_le_const hρ]
      with i hf hi hx hsi hci hti hdi hzi hki hli
  obtain ⟨J,hJ,hj⟩ := hi _ hti
  let g := fun n => w i n * z i n
  let F := generalFactor u b Q (X i) α (s i) (c i) g
  let L := cellIntegral (logPhase u b (fun j => (c i j).t)) J
  let U := joint u b (fun j => (s i j).value) g J
  have h₁ : ‖U - F*L‖ ≤ ρ * X i :=
    hf (s i) (c i) hsi hci g (((hw i).enlarge hm).mul hzi) J hJ
  have h₂ : ‖U‖ ≤ ρ * X i := by
    have hu' : U = ∑ n ∈ J, markedRow u b (s i) (w i) n * z i n := by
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

end
end AffineElliott
end
