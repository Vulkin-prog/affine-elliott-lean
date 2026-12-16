module

public import AffineElliott.RoughWaves
public import AffineElliott.LogDecay
public import AffineElliott.Dyadic
public import AffineElliott.Observation

/-! # Negligible marginals of the rough-part wave tests -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {A δ : ℝ}

theorem one_form : Forms (fun _ : Fin 1 => 1) (fun _ => 0) :=
  ⟨one_pos,fun _ => one_pos,fun _ _ _ => Subsingleton.elim _ _⟩

theorem dyadic_wave_small (hδ : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ Y : ℝ in atTop, ∀ y : ℝ, 0 ≤ y → y ≤ splitScale Y 1 →
      ∀ t : ℝ, R < |t| → |t| ≤ Y^2 → ∀ I : Finset ℕ, InScale Y I →
      ‖∑ n ∈ I, roughWave y t n‖ ≤ δ*Y := by
  obtain ⟨R,hR,hr⟩ := log_decay one_form _ (half_pos hδ)
  refine ⟨R,hR,?_⟩
  filter_upwards [hr,rough_wave_formula one_form (by norm_num : (1:ℝ)≤2) (half_pos hδ)]
    with Y h h₁ y hy hy' t ht ht' I hi
  let a := fun _ : Fin 1 => (1:ℕ)
  let b := fun _ : Fin 1 => (0:ℤ)
  let τ := fun _ : Fin 1 => t
  have hh := h₁ y hy hy' τ (fun _ => by simpa only [rpow_two]) I hi
  have hv : ‖cellIntegral (logPhase a b τ) I‖ ≤ δ/2 * Y := by
    by_contra! he
    have e := h τ I hi he.le 0
    exact ht.not_ge (by simpa [moment,τ] using e)
  have he : joint a b (fun i => roughWave y (τ i)) (fun _ => 1) I = ∑ n ∈ I, roughWave y t n := by
    simp [joint,lin,a,b,τ]
  rw [← he]
  apply (norm_le_norm_sub_add _ _).trans
  refine (add_le_add hh ?_).trans (show δ/2*Y + δ/2*Y ≤ δ*Y by linarith)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (waveProduct_bound one_form y τ)).trans hv

/-- Each marginal is small uniformly in polylogarithmic cutoffs and all
frequencies between the fourth root and the summation length. -/
theorem prefix_wave_small (hA : 0 < A) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ y : ℝ, 0 ≤ y → y ≤ (log N)^A →
      ∀ t : ℝ, (N:ℝ)^((1:ℝ)/4) ≤ |t| → |t| ≤ N →
      ‖∑ n ∈ Ioc 0 N, roughWave y t n‖ ≤ δ*N := by
  obtain ⟨R,_,hR⟩ := dyadic_wave_small (half_pos hδ)
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp (hR.and (polylog_below hA))
  have hg := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (show 0 < δ/4 by positivity)
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [scale_floor hδ,hg.eventually_ge_atTop Y₀,ht.eventually_gt_atTop R,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (1:ℝ)]
      with N hh hN hR hx y hy hy' t ht ht'
  rw [show Ioc 0 N = Icc 1 N by ext; simp; omega]
  by_contra! hb
  obtain ⟨Y,hY,_,I,hi,hs⟩ := extract_scale (roughWave_bound y t) (N:=N) hδ hb
  obtain ⟨_,he⟩ := hh Y hY
  obtain ⟨hu,h⟩ := hY₀ Y (hN.trans hY.le)
  exact hs.not_ge (hu y hy (hy'.trans (h _ hx he)) t (hR.trans_le ht) (ht'.trans he) I hi)

def waveTest (t : ℝ) : Observation where
  test d _ := arch t d
  bound _ h _ := ((arch_phase t).2 _ h).le

theorem waveTest_mean (N : ℕ) (t y : ℝ) :
    (waveTest t).mean N y = (∑ n ∈ Ioc 0 N, roughWave y t n) / N := by
  have e : ∀ n ∈ Ioc 0 N, ∑ b, (waveTest t).test (rough y n) b = 2*roughWave y t n := by
    intro n hn
    simp [waveTest,roughWave,positivePart,(mem_Ioc.mp hn).1.ne',two_mul]
  rw [Observation.mean,Nat.cast_ofNat,Nat.floor_natCast,Complex.ofReal_natCast,sum_congr rfl e,← mul_sum,
    mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0)]

theorem marginal_small (hA : 0 < A) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ y : ℝ, 0 ≤ y → y ≤ (log N)^A →
      ∀ t : ℝ, (N:ℝ)^((1:ℝ)/4) ≤ |t| → |t| ≤ N →
      ‖(waveTest t).mean N y‖ ≤ δ := by
  filter_upwards [prefix_wave_small hA hδ,eventually_gt_atTop 0]
    with N h hn y hy hy' t ht ht'
  rw [waveTest_mean,norm_div,Complex.norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr hn)]
  exact h _ hy hy' _ ht ht'

end
end AffineElliott
end
