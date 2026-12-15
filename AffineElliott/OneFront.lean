module

public import AffineElliott.OneWeighted

/-! # Uniform cancellation after a progression and a moving prefix -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


theorem GeneralSite.testOne_disk (s : GeneralSite) {X : ℝ} (hx : 0 < X)
    (hz : slowSplit s.cutoff ≤ s.cutoff) (o : Option Candidate) (n : ℕ) :
    ‖s.testOne X o n‖ ≤ 1 := by
  rcases n.eq_zero_or_pos with h|h
  · subst n
    cases o <;> simp [testOne,GeneralSite.value,marked,GeneralSite.approx,positivePart]
  exact s.testOne_bound hx hz o n h

open OAI.Erdos3
namespace Stretch
variable {a l m t d M : ℕ} {b : ℤ} {f w : ℕ → ℂ}

theorem front_large {δ X : ℝ} {d : ℕ} (hδ : 0 < δ) (hx : 4 ≤ X) (ht : t ≤ dyadSize X)
    (hb : ∀ n, ‖f n‖ ≤ 1) (h : δ ≤ globalGowers (d+1) (front ⌈X⌉₊ t f) X) :
    (blockDensity d * δ^(2^(d+1))/2)*X ≤ t := by
  have h₀ := blockDensity_pos d
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h _) h₀.le)
    (dyadSize_lower hx) (by linarith) (mul_nonneg h₀.le
      (pow_nonneg (blockGowers_nonneg _ _ _ _) _))).trans
    (front_mass hb d _ _ ht (dyadSize_pos hx))

theorem front_bound (ha : 0 < a) (b : ℤ) (hM : 0 < M) (d : ℕ) (K : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ A : ℝ in atTop, ∀ (X : ℝ) (s : GeneralSite) (o : Option Candidate),
      A ≤ s.cutoff → s.cutoff ≤ X → SingleChoice s.f s.cutoff A K o →
      ∀ w, Weight M w → ∀ t : ℕ, t ≤ dyadSize X →
      globalGowers (d+1) (front ⌈X⌉₊ t (readAt a b (s.testOne X o) w)) X < δ := by
  let C := 2*((Katai.prefixFactor a:ℝ)+a)
  let c := blockDensity d * δ^(2^(d+1))/2
  let R := coeff d * δ^(2^(d+1))
  let ε := min 1 (R/(a:ℝ)^(d+2))
  have h₀ := blockDensity_pos d
  have h₁ := coeff_pos d
  have hc : 0 < c := by unfold c;positivity
  have hR : 0 < R := by unfold R;positivity
  have he : 0 < ε := by unfold ε;positivity
  have hh := weighted hc (by unfold C;positivity : 0 ≤ C) (Nat.mul_pos ha hM) d K he
  obtain ⟨Y,hY⟩ := eventually_atTop.mp ((Katai.maps_all ha b zero_lt_one).and
    (tendsto_log_atTop.eventually_ge_atTop 1))
  filter_upwards [hh,eventually_ge_atTop Y,eventually_ge_atTop 4]
    with A h hA hA' X s o hy hX hs w hw t ht
  have hx := hA'.trans (hy.trans hX)
  have hx' : 0 < X := by linarith
  have hy' := (hY _ (hA.trans hy)).2
  have hz := slow_split_le hy' (by linarith)
  have hb (n) : ‖readAt a b (s.testOne X o) w n‖ ≤ 1 := by
    rw [readAt,norm_mul]
    exact disk_weight_mul (s.testOne_disk hx' hz o _) (norm_nonneg _) (hw.2 _)
  by_contra! hl
  have hl' := front_large hδ hx ht hb hl
  have ht' := Nat.cast_pos.mp ((mul_pos hc hx').trans_le hl')
  have ht₀ : (dyadSize X:ℝ) ≤ 2*X := closedDyad_card (by linarith)
  have hm : lin a b ⌈X⌉₊ ∈ Ioc 0 (Katai.prefixFactor a * dyadSize X) :=
    (hY _ (hA.trans (hy.trans hX))).1 _ (by rw [one_mul];exact Nat.le_ceil _)
      (by linarith [Nat.ceil_lt_add_one hx'.le])
  obtain ⟨hp,hp'⟩ := mem_Ioc.mp hm
  have hC : (lin a b ⌈X⌉₊:ℝ) + (↑(a*t:ℕ):ℝ) ≤ C*X := by
    rw [Nat.cast_mul,show C*X = Katai.prefixFactor a*(2*X)+a*(2*X) by unfold C;ring]
    apply add_le_add
    · apply (Nat.cast_le.mpr hp').trans
      rw [Nat.cast_mul]
      gcongr
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr ht).trans ht₀) (by positivity)
  have he' := h X s o hy hX hs _ _ hp hC
    (hl'.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left t ha))) _ (progression_weight ha b hw)
  have ht'' := prefix_transport ha hp hw ht' ht d (s.testOne X o)
  have hsmall := (pow_le_of_le_one (blockGowers_nonneg _ _ _ _) (he'.le.trans
    (min_le_left ..)) (by positivity : 2^(d+1) ≠ 0)).trans_lt (he'.trans_le (min_le_right ..))
  have hc' := (lt_div_iff₀' (by positivity : 0 < (a:ℝ)^(d+2))).mp hsmall
  exact hc'.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hl _) h₁.le).trans ht'')

end Stretch

end
end AffineElliott
end
