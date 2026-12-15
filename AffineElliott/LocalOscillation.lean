module

public import AffineElliott.SpacedBoxes

/-! # A finite estimate at the local height scale -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k P h s d H : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {t : Fin k → ℝ}
    {X B C δ : ℝ} {w : ℕ → ℂ}

def localFrequency (v t : Fin k → ℝ) (X : ℝ) (H s : ℕ) :=
  momentSize v t X * ((H:ℝ)/X)^s

def frequencyThreshold (k d h s : ℕ) := (h:ℝ)^(switchPower k d) * (4*(h:ℝ)^2)^s

theorem line_mesh (ht : 0 < (h:ℝ)) (hx : 0 < X) (hH : 4*(h:ℝ)^2 ≤ H)
    (hh : (H:ℝ) ≤ 2*X) (hb₀ : 0 ≤ B) (hb : frequencyThreshold k d h s ≤ B*((H:ℝ)/X)^s) :
    ∃ l : ℕ, (↑(h*l):ℝ) ≤ X/h ∧ 2*(↑(h*l):ℝ) ≤ H/h ∧
      (h:ℝ)^(switchPower k d) ≤ B*((l:ℝ)/X)^s := by
  let l := ⌊(H:ℝ)/(2*(h:ℝ)^2)⌋₊
  have hu : (l:ℝ) * (2*(h:ℝ)^2) ≤ H :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hl : (H:ℝ) ≤ 4*(h:ℝ)^2*l := by
    have h₁ : (H:ℝ) < ((l:ℝ)+1)*(2*(h:ℝ)^2) :=
      (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
    linarith
  refine ⟨l,?_,?_,?_⟩
  · rw [Nat.cast_mul, le_div_iff₀ ht]; linarith
  · rw [Nat.cast_mul, le_div_iff₀ ht]; linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (4*(h:ℝ)^2)^s)
  refine hb.trans ?_
  rw [mul_assoc,← mul_pow,div_mul_eq_mul_div,mul_comm (l:ℝ)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hl hx.le) _) hb₀

def signalCost (d : ℕ) (δ : ℝ) := blockDensity d * δ^(2^(d+1)) / 2

theorem signalCost_pos (d : ℕ) (hδ : 0 < δ) : 0 < signalCost d δ :=
  half_pos (mul_pos (blockDensity_pos _) (by positivity))

theorem spaced_maximal [NeZero h] {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    (hx : 1 ≤ X) (hδ : 0 < δ) (ht : (s+1:ℕ)/ (h:ℝ) ≤ signalCost s δ)
    {l : ℕ} (hl : 2*(↑(h*l):ℝ) ≤ H/h) :
    maxTotal X H C (blockGowers (s+1) f) ≤
      2*X*δ + bandFactor C / signalCost s δ *
        ∑ n ∈ closedDyad X, (pairedBox (fun _ => spaced h l) (s+1) f n).re := by
  let v := fun _ : ℕ => spaced h l
  let p := fun n => (pairedBox v (s+1) f n).re
  have hμ := signalCost_pos s hδ
  refine le_trans (localSup_sum_bound hδ.le zero_le_one hμ p (pairedBox_nonneg _ _ _)
    (fun _ _ a m _ => blockGowers_le_one s a m (fun x _ => hf x)) ?_) ?_
  · intro x _ a m ha hf'
    have hb := blockGowers_pairedBox v s hf a m ha.1
    rw [one_pow,mul_one] at hb
    have h₁ : 2 * (boxWidth v (s+1):ℝ) ≤ signalCost s δ * m := by
      have h₂ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (s+1))
      have h₃ := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) H)
      have h₄ := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr ha.2.1) hμ.le
      have h₅ : (boxWidth v (s+1):ℝ) ≤ (↑(s+1):ℝ)*↑(h*l) := by
        rw [← Nat.cast_mul]
        exact_mod_cast spaced_width h l (s+1)
      rw [div_mul_eq_mul_div,mul_div_assoc] at h₃
      linarith only [h₂,h₃,h₄,h₅]
    have h₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hf'.le (2^(s+1))) (blockDensity_pos s).le)
        (Nat.cast_nonneg (α:=ℝ) m)
    unfold signalCost at h₁ ⊢
    dsimp [p]
    linarith only [hb,h₁,h₂]
  · rw [one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (closedDyad_card hx) hδ.le) le_rfl

/-- Finite local cancellation for arbitrary periodic weights. The height
threshold depends on h, not on the length of the ambient interval. -/
theorem log_high_maximal [NeZero h] (ha : Forms a b) (hX : 2*shiftRadius (beta a b) ≤ X)
    (ht : 2 ≤ (h:ℝ)) (hd : 0 < d) (hδ : 0 < δ) (hC : (s+1:ℕ)/(h:ℝ) ≤ signalCost s δ)
    (hc : slopeMajorant (beta a b) (d+(s+1)) ≤ h)
    (hs : packingCost (beta a b) (d+(s+1)) < h)
    (hx : (h:ℝ)^(requiredPower k d) ≤ X) (hH : 4*(h:ℝ)^2 ≤ H) (hh : (H:ℝ) ≤ 2*X)
    (hb : frequencyThreshold k d h (s+1) ≤ localFrequency (beta a b) t X H (s+1))
    (hu : momentSize (beta a b) t X ≤ X^d)
    (hP : 0 < P) (hp : (P:ℝ) ≤ h) (hw : Weight P w) (C : ℝ) :
    maxTotal X H C (blockGowers (s+1) (phaseRow w (logPhase a b t))) ≤
      (2*δ + bandFactor C / signalCost s δ * boxFactor k (s+1)/h) * X := by
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge (beta a b)]
  have hx₀ := zero_lt_one.trans_le h₀
  obtain ⟨l,hl,hl',hbl⟩ := line_mesh (show 0 < (h:ℝ) by positivity) hx₀ hH hh
    (momentSize_nonneg _ _ hx₀.le) hb
  have hh' := log_high_boxes ha hX (closedDyad_inScale hx₀.le) ht hd hc hs hx hbl hu hl hP hp hw
  have hd' := div_nonneg (bandFactor_pos C).le (signalCost_pos s hδ).le
  refine (spaced_maximal (C:=C) (phaseRow_bound hw _) h₀ hδ hC hl').trans ?_
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh' hd')).trans_eq (by ring)

/-- A polynomial height box suffices. The H-scaled joint moment is
the only frequency that must diverge. The period stays fixed here. -/
theorem log_local_decay (ha : Forms a b)
    {X : ℕ → ℝ} {H : ℕ → ℕ} {t : ℕ → Fin k → ℝ} {w : ℕ → ℕ → ℂ} {A : ℝ}
    (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hh : ∀ᶠ i in atTop, (H i:ℝ) ≤ 2*X i)
    (hP : 0 < P) (hw : ∀ᶠ i in atTop, Weight P (w i))
    (ht : ∀ᶠ i in atTop, ∀ j, |t i j| ≤ X i ^ A)
    (hb : Tendsto (fun i => localFrequency (beta a b) (t i) (X i) (H i) (s+1)) atTop atTop)
    (C : ℝ) :
    UniformSmall X H C s (fun i => phaseRow (w i) (logPhase a b (t i))) := by
  intro ε hε
  let δ := ε/4
  have hδ : 0 < δ := by unfold δ; positivity
  let d := ⌈A+1⌉₊+1
  have hd : 0 < d := Nat.succ_pos _
  have ha' : A+1 ≤ (d:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hn : Tendsto (fun i : ℕ => (i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have e₁ : Tendsto (fun h : ℕ => (↑(s+1):ℝ)/h) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have e₂ : Tendsto (fun h : ℕ => bandFactor C / signalCost s δ * boxFactor k (s+1)/h)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  let v := beta a b
  obtain ⟨h,h₂,hp,hc,hs,he,he'⟩ := ((hn.eventually_ge_atTop 2).and
    ((hn.eventually_ge_atTop P).and ((hn.eventually_ge_atTop (slopeMajorant v (d+(s+1)))).and
    ((hn.eventually_gt_atTop (packingCost v (d+(s+1)))).and
    ((e₁.eventually_le_const (signalCost_pos s hδ)).and (e₂.eventually_le_const (half_pos hε))))))).exists
  have : NeZero h := ⟨(Nat.cast_pos.mp (show (0:ℝ) < h by linarith)).ne'⟩
  filter_upwards [hX.eventually_ge_atTop (2*shiftRadius v),hX.eventually_ge_atTop 1,
    hX.eventually_ge_atTop ((h:ℝ)^(requiredPower k d)),(hn.comp hH).eventually_ge_atTop (4*(h:ℝ)^2),
    hh,hw,ht,hX.eventually (momentSize_eventually v A),hb.eventually_ge_atTop
      (frequencyThreshold k d h (s+1))] with i hx hx₁ hx' hhi hhi' hwi hti hmi hbi
  have hu : momentSize v (t i) (X i) ≤ (X i)^d :=
    (hmi (t i) hti).trans ((rpow_le_rpow_of_exponent_le hx₁ ha').trans_eq (rpow_natCast _ _))
  rw [Real.norm_of_nonneg (maxTotal_nonneg zero_le_one (fun a' m _ _ =>
    blockGowers_le_one s a' m fun n _ => phaseRow_bound hwi _ n))]
  refine (log_high_maximal ha hx h₂ hd hδ he hc hs hx' hhi hhi' hbi hu hP hp hwi C).trans ?_
  exact mul_le_mul_of_nonneg_right (by unfold δ at *; linarith only [he']) (zero_le_one.trans hx₁)

end
end AffineElliott
end
