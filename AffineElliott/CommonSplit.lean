module

public import AffineElliott.RebaseSite
public import AffineElliott.FormulaCells

/-! # Representing all individual model factors at one auxiliary threshold -/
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

def commonSites (x α : ℝ) (s : Fin (k+1) → GeneralSite) (e : Fin (k+1) → Candidate) :=
  fun j => (s j).rebase x (freeCut s x α j) (e j)

def freeFactor (a : Fin (k+1) → ℕ) (b : Fin (k+1) → ℤ) (M : ℕ) (x α : ℝ)
    (s : Fin (k+1) → GeneralSite) (e : Fin (k+1) → Candidate) (w : ℕ → ℂ) :=
  (∏ j, (s j).amplitude x (freeCut s x α j) (e j).H) *
    finiteMean a b M (modelLevel (blockLevel M e) (splitScale x 1)) w
      (fun j => (s j).finitePart (e j) (freeCut s x α j))

theorem common_admissible {x : ℝ} (hx : 0 < x) (α : ℝ)
    (s : Fin (k+1) → GeneralSite) (e : Fin (k+1) → Candidate) (j : Fin (k+1)) :
    (commonSites x α s e j).admissible x 1 := GeneralSite.rebase_admissible _ _ _ hx

theorem FreeRange.common {x : ℝ} {s : Fin (k+1) → GeneralSite}
    (h : FreeRange s x α R) (hu : α ≤ 1) (hr : 1 ≤ R) (hl : 1 ≤ log x) :
    (∀ j, freeCut s x α j ≤ splitScale x 1) ∧ splitScale x 1 ≤ x := by
  have hy := zero_lt_one.trans_le (hr.trans h.1)
  have hx := hy.trans_le h.2.1
  refine ⟨fun j => ?_,slow_split_le hl hx⟩
  unfold freeCut
  split
  · exact exp_le_exp.mpr (rpow_le_rpow (log_nonneg (hr.trans h.1))
      (log_le_log hy h.2.1) (by norm_num : (0:ℝ) ≤ 1/3))
  exact exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hl (by linarith : α/3 ≤ 1/3))

theorem common_model {x : ℝ} {s : Fin (k+1) → GeneralSite}
    (h : FreeRange s x α R) (hu : α ≤ 1) (hr : 1 ≤ R) (hl : 1 ≤ log x)
    (e : Fin (k+1) → Candidate) (w : ℕ → ℂ) :
    modelRow a b x 1 (commonSites x α s e) e w = freeModel a b x α s e w := by
  obtain ⟨hz,hy⟩ := h.common hu hr hl
  have hx := hr.trans (h.1.trans h.2.1)
  simp only [modelRow,freeModel,modelSite,commonSites,fun j =>
    GeneralSite.rebase_approx (s j) (e j) hx (hz j) hy]

theorem common_factor {x : ℝ} {s : Fin (k+1) → GeneralSite}
    (h : FreeRange s x α R) (hu : α ≤ 1) (hr : 1 ≤ R) (hl : 1 ≤ log x)
    (e : Fin (k+1) → Candidate) (w : ℕ → ℂ) :
    generalFactor a b M x 1 (commonSites x α s e) e w = freeFactor a b M x α s e w := by
  obtain ⟨hz,hy⟩ := h.common hu hr hl
  have hx := hr.trans (h.1.trans h.2.1)
  simp only [generalFactor,generalArithmetic,freeFactor,commonSites,fun j =>
    GeneralSite.rebase_amplitude (s j) (e j) hx (hz j) hy,fun j =>
    GeneralSite.rebase_part (s j) (e j) x (hz j)]

theorem system_box {r : ℕ} {a : Fin r → ℕ} {b : Fin r → ℤ}
    (ha : Forms a b) (hK : 1 ≤ K) :
    ∀ᶠ x : ℝ in atTop, ∀ (s : Fin r → GeneralSite) (c : Fin r → Candidate),
      SystemFit (beta a b) s c x K → ∀ j, (c j).inBox x (r+1) := by
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop K,eventually_ge_atTop 1,
    eventually_ge_atTop (amplification (beta a b)*K)] with x hl hx hp s c h j
  refine ⟨(h.2 j).1.trans (hl.trans ((rpow_one _).symm.le.trans
    (rpow_le_rpow_of_exponent_le (hK.trans hl) (by simp)))),?_⟩
  apply (height_bound ha.2.2 hx (zero_le_one.trans hK) h.1 j).trans
  apply (mul_le_mul_of_nonneg_right hp (pow_nonneg (zero_le_one.trans hx) _)).trans
  rw [← pow_succ',← Nat.cast_one (R:=ℝ),← Nat.cast_add,rpow_natCast]
  exact pow_le_pow_right₀ hx (by omega)

theorem common_replacement (hG : FreeAssumption k) (ha : Forms a b) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (hK : 1 ≤ K) (hX : Tendsto X atTop atTop)
    (hs : FreeSites X s α) (hw : ∀ i, Weight M (w i))
    (ht : ∀ᶠ i in atTop, SystemFit (beta a b) (s i) (e i) (X i) K) (d : ℕ) :
    CubeSmall X d (fun i n => markedRow a b (s i) (w i) n -
      modelRow a b (X i) 1 (commonSites (X i) α (s i) (e i)) (e i) (w i) n) := by
  apply (free_replacement hG ha hM hα hu hK hX hs hw ht d).congr hX
  filter_upwards [hs 1,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1] with i hi hl n _
  rw [common_model hi hu le_rfl hl]

end
end AffineElliott
end
