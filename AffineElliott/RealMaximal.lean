module

public import AffineElliott.RefinedBlocks

/-! # Maximal decay of the real cube norm at high frequency -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k h s H : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {t : Fin k → ℝ}
    {X C δ : ℝ}

theorem spaced_signal [NeZero h] {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    (hδ : 0 < δ) (ht : (s+1:ℕ)/ (h:ℝ) ≤ signalCost s δ)
    {l : ℕ} (hl : 2*(↑(h*l):ℝ) ≤ H/h) {a m : ℕ} (hm : 0 < m) (hH : H ≤ m)
    (hf' : δ < blockGowers (s+1) f a m) :
    signalCost s δ * m ≤ ∑ n ∈ Ico a (a+m),
      (pairedBox (fun _ => spaced h l) (s+1) f n).re := by
  let v := fun _ : ℕ => spaced h l
  have hμ := signalCost_pos s hδ
  have hb := blockGowers_pairedBox v s hf a m hm
  rw [one_pow,mul_one] at hb
  have h₁ : 2 * (boxWidth v (s+1):ℝ) ≤ signalCost s δ * m := by
    have h₂ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (s+1))
    have h₃ := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) H)
    have h₄ := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hH) hμ.le
    have h₅ : (boxWidth v (s+1):ℝ) ≤ (↑(s+1):ℝ)*↑(h*l) := by
      rw [← Nat.cast_mul]
      exact_mod_cast spaced_width h l (s+1)
    rw [div_mul_eq_mul_div,mul_div_assoc] at h₃
    linarith only [h₂,h₃,h₄,h₅]
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hf'.le (2^(s+1))) (blockDensity_pos s).le)
      (Nat.cast_nonneg (α:=ℝ) m)
  unfold signalCost at h₁ ⊢
  change _ ≤ ∑ n ∈ Ico a (a+m), (pairedBox v (s+1) f n).re
  linarith only [hb,h₁,h₂]

theorem refined_signal [NeZero h] {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    (hδ : 0 < δ) (ht : (s+1:ℕ)/ (h:ℝ) ≤ signalCost s δ)
    {l N : ℕ} (hn : 0 < N) (hl : 2*(↑(h*l):ℝ) ≤ (↑(N*H):ℝ)/h)
    {a m : ℕ} (hm : 0 < m) (hH : H ≤ m)
    (hf' : δ < blockGowers (s+1) f (N*a) (N*m)) :
    signalCost s δ * m ≤ ∑ n ∈ Ico a (a+m),
      cellMean N (fun x => (pairedBox (fun _ => spaced h l) (s+1) f x).re) n := by
  rw [cellMean_sum N _ (Nat.le_add_right _ _),Nat.mul_add,le_div_iff₀ (by positivity : 0 < (N:ℝ)),
    mul_assoc,mul_comm (m:ℝ),← Nat.cast_mul]
  exact spaced_signal hf hδ ht hl (Nat.mul_pos hn hm) (Nat.mul_le_mul_left _ hH) hf'

/-- The height vector is arbitrary. Refinement can take place after it
has been specified and the number of integer blocks is finite. -/
theorem real_high_maximal [NeZero h] (ha : Forms a b) (hX : 2*shiftRadius (beta a b) ≤ X)
    (hX' : 4 ≤ X) (ht : 2 ≤ (h:ℝ)) (ht' : (h:ℝ) ≤ X)
    (hδ : 0 < δ) (hC : (s+1:ℕ)/(h:ℝ) ≤ signalCost s (δ/2))
    (hc : slopeMajorant (beta a b) (1+(s+1)) ≤ h)
    (hs : packingCost (beta a b) (1+(s+1)) < h)
    (hx : (h:ℝ)^(requiredPower k 1) ≤ X) (hH : 4*(h:ℝ)^2 ≤ H) (hh : (H:ℝ) ≤ 2*X)
    (hb : frequencyThreshold k 1 h (s+1) ≤ localFrequency (beta a b) t X H (s+1)) (C : ℝ) :
    maxTotal X H C (logRoot s a b t) ≤
      (2*δ + bandFactor C / signalCost s (δ/2) * (boxFactor k (s+1)+1)/h) * X := by
  have h₀ : 1 ≤ X := by linarith
  have hx₀ := zero_lt_one.trans_le h₀
  let B := momentSize (beta a b) t X
  have hnat : Tendsto (fun i : ℕ => (i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨N,hn,hn',he⟩ := ((eventually_gt_atTop 0).and
    ((hnat.eventually_ge_atTop B).and (sampled_log_all ha hX t s hδ))).exists
  have hn₀ : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hn₁ : (0:ℝ) < N := by positivity
  have hμ := signalCost_pos s (half_pos hδ)
  have h₁ : 4*(h:ℝ)^2 ≤ (↑(N*H):ℝ) := by
    rw [Nat.cast_mul]; exact hH.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hn₀)
  have h₂ : (↑(N*H):ℝ) ≤ 2*(X*N) := by
    rw [Nat.cast_mul,mul_comm (N:ℝ),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh hn₁.le
  have h₃ : frequencyThreshold k 1 h (s+1) ≤ B * ((↑(N*H):ℝ)/(X*N))^(s+1) := by
    rw [Nat.cast_mul,mul_comm (N:ℝ),mul_div_mul_right _ _ hn₁.ne']
    exact hb
  obtain ⟨l,hl,hl',hbl⟩ := line_mesh (show 0 < (h:ℝ) by positivity)
    (mul_pos hx₀ hn₁) h₁ h₂ (momentSize_nonneg _ _ hx₀.le) h₃
  let f := sampledWave N (logPhase a b t)
  let p := fun x => (pairedBox (fun _ => spaced h l) (s+1) f x).re
  have hnz (x) : 0 ≤ p x := pairedBox_nonneg _ _ _ _
  have hf := sampledWave_disk N (logPhase a b t)
  have hdisk (x) : p x ≤ 1 := pairedBox_disk _ _ hf _
  have hu : B ≤ (X*N)^1 := by rw [pow_one];exact hn'.trans (le_mul_of_one_le_left hn₁.le h₀)
  have hp := refined_boxes ha hX hn (closedDyad_inScale (mul_nonneg hx₀.le hn₁.le)) ht
    one_pos hc hs hx hbl hu hl
  have hv : ∑ n ∈ closedDyad X, cellMean N p n ≤ (boxFactor k (s+1)+1) * X / h := by
    apply (cellMean_dyad hnz hdisk hn hX').trans
    apply (add_le_add (div_le_div_of_nonneg_right hp hn₁.le)
      ((one_le_div (by positivity : 0 < (h:ℝ))).mpr ht')).trans_eq
    rw [mul_div_right_comm,mul_div_assoc]
    field_simp
  refine le_trans (localSup_sum_bound hδ.le zero_le_one hμ (cellMean N p)
    (cellMean_nonneg hnz N) ?_ ?_) ?_
  · intro x _ u m hu'
    exact (logRoot_bounds ha (hX.trans (block_left hx₀.le hu'.1 hu'.2.2.1)) t s m).2.1
  · intro x _ u m hu' hlarge
    exact refined_signal hf (half_pos hδ) hC hn hl' hu'.1 hu'.2.1
      (he u m hu'.1 hu'.2.2.1 hlarge)
  rw [one_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right (closedDyad_card h₀) hδ.le)
    (mul_le_mul_of_nonneg_left hv (div_nonneg (bandFactor_pos _).le hμ.le))).trans_eq (by ring)

theorem real_local_decay (ha : Forms a b)
    {X : ℕ → ℝ} {H : ℕ → ℕ} {t : ℕ → Fin k → ℝ}
    (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hh : ∀ᶠ i in atTop, (H i:ℝ) ≤ 2*X i)
    (hb : Tendsto (fun i => localFrequency (beta a b) (t i) (X i) (H i) (s+1)) atTop atTop)
    (C : ℝ) : LocalSmall X H C (fun i => logRoot s a b (t i)) := by
  intro ε hε
  let δ := ε/4
  have hδ : 0 < δ := by unfold δ; positivity
  have hn : Tendsto (fun i : ℕ => (i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have e₁ : Tendsto (fun h : ℕ => (↑(s+1):ℝ)/h) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have e₂ : Tendsto (fun h : ℕ =>
      bandFactor C / signalCost s (δ/2) * (boxFactor k (s+1)+1)/h)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  let v := beta a b
  obtain ⟨h,h₂,hc,hs,he,he'⟩ := ((hn.eventually_ge_atTop 2).and
    ((hn.eventually_ge_atTop (slopeMajorant v (1+(s+1)))).and
    ((hn.eventually_gt_atTop (packingCost v (1+(s+1)))).and
    ((e₁.eventually_le_const (signalCost_pos s (half_pos hδ))).and
      (e₂.eventually_le_const (half_pos hε)))))).exists
  have : NeZero h := ⟨(Nat.cast_pos.mp (show (0:ℝ) < h by linarith)).ne'⟩
  filter_upwards [hX.eventually_ge_atTop (2*shiftRadius v),hX.eventually_ge_atTop 4,
    hX.eventually_ge_atTop h,hX.eventually_ge_atTop ((h:ℝ)^(requiredPower k 1)),
    (hn.comp hH).eventually_ge_atTop (4*(h:ℝ)^2),hh,hb.eventually_ge_atTop
      (frequencyThreshold k 1 h (s+1))] with i hx hx₁ hx₂ hx' hhi hhi' hbi
  have hxx : 0 ≤ X i := by linarith
  rw [Real.norm_of_nonneg (maxTotal_nonneg zero_le_one (fun u m hm hu =>
    (logRoot_bounds ha (hx.trans (block_left hxx hm hu)) (t i) s m).2.1))]
  refine (real_high_maximal ha hx hx₁ h₂ hx₂ hδ he hc hs hx' hhi hhi' hbi C).trans ?_
  exact mul_le_mul_of_nonneg_right (by unfold δ at *; linarith only [he']) hxx

end
end AffineElliott
end
