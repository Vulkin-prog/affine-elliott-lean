module

public import AffineElliott.TameLog

/-! # Derivative bounds uniform under refinement of the sampling grid -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k d : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {v t : Fin k → ℝ} {X T x N : ℝ} {I : Finset ℕ}

def refined (N : ℝ) (φ : ℝ → ℝ) (x : ℝ) := φ (x/N)

theorem refined_bounds (hn : 1 ≤ N) (hx : 1 ≤ X) (hi : InScale (X*N) I) (hc : Cells I x) :
    X ≤ x/N ∧ x/N ≤ 3*X := by
  have hp := zero_lt_one.trans_le hn
  obtain ⟨hl,h⟩ := hc.bounds hi (one_le_mul_of_one_le_of_one_le hx hn)
  rw [le_div_iff₀ hp,div_le_iff₀ hp,mul_assoc]
  exact ⟨hl,h⟩

theorem refined_packing (hv : Function.Injective v) (hX : 2*shiftRadius v ≤ X)
    (hn : 1 ≤ N) (hi : InScale (X*N) I) (hb : 0 < momentSize v t X)
    (ht : 1 ≤ T) (hR : T^(lossPower k) ≤ X) (d : ℕ) (hp : packingCost v d < T) :
    SparseCells I (fun x => smallSlope v t X T d (x/N)) (X*N/T) k := by
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge v]
  have hx := zero_lt_one.trans_le h₀
  have ht' := zero_lt_one.trans_le ht
  have hn' := zero_lt_one.trans_le hn
  intro x he hs
  have hu (i) := refined_bounds hn h₀ hi (he i).1
  have hs' : SeparatedPoints (fun i => x i / N) (X/T) := by
    intro i j hij
    rw [← sub_div,abs_div,abs_of_pos hn',le_div_iff₀ hn',div_mul_eq_mul_div]
    exact hs i j hij
  obtain ⟨h₁,h₂⟩ := inverse_points ht hx hu hs'
  let B := momentSize v t X
  let E := (3^(d+1)+taylorCost v d) * (B / T^(lossPower k))
  have hE : 0 ≤ E := mul_nonneg (add_nonneg (by positivity) (taylorCost_nonneg _ _))
    (div_nonneg hb.le (by positivity))
  have hl := interpolate_bound (by linarith : 1 ≤ 9*T) h₁ h₂ hE
    (u:=logCoeff v t X d) (fun i => slope_small hv hX (hu i).1 (hu i).2
      (by positivity) hR d (le_of_lt (he i).2))
  have hm : B ≤ (packingCost v d/T)*B := by
    refine (sum_le_card_nsmul _ _ _ (fun l _ => (logCoeff_ge _ _ hx _ l).trans (hl l))).trans_eq ?_
    rw [card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold E B packingCost lossPower
    rw [pow_succ T (k*k),mul_pow]
    field_simp
  exact (lt_irrefl B) (hm.trans_lt (mul_lt_of_lt_one_left hb ((div_lt_one ht').mpr hp)))

theorem refined_deriv {φ : ℝ → ℝ} {y : ℝ} (_hn : 0 < N) (h : HasDerivAt φ y (x/N)) :
    HasDerivAt (refined N φ) (y/N) x := by
  have he := h.comp x ((hasDerivAt_id' x).div_const N)
  rw [← mul_div_assoc,mul_one] at he
  exact he

theorem refined_slope_deriv (hn : 0 < N) (hp : ∀ j, 0 < x/N + v j)
    (t : Fin k → ℝ) (d : ℕ) :
    HasDerivAt (fun y => logSlope v t d (y/N) / N^(d+1))
      (logSlope v t (d+1) (x/N) / N^(d+2)) x := by
  have he := (refined_deriv hn (logSlope_deriv d t hp)).div_const (N^(d+1))
  rw [div_div] at he
  rw [pow_succ' N (d+1)]
  exact he

theorem refined_log (ha : Forms a b) (hX : 2*shiftRadius (beta a b) ≤ X)
    (hn : 1 ≤ N) (hi : InScale (X*N) I) (t : Fin k → ℝ) (T : ℝ) (d : ℕ)
    (he : ∀ x, Cells I x → ¬ smallSlope (beta a b) t X T d (x/N)) :
    scaledJet I (refined N (logPhase a b t)) k d (X*N) T
      (momentSize (beta a b) t X) (slopeMajorant (beta a b) d) := by
  let v := beta a b
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge (beta a b)]
  have hx := zero_lt_one.trans_le h₀
  have hn' := zero_lt_one.trans_le hn
  have hp (x) (h : Cells I x) := translate_pos hX (refined_bounds hn h₀ hi h).1
  have hb := momentSize_nonneg v t hx.le
  apply jet_of_derivatives (fun i y => logSlope v t i (y/N) / N^(i+1)) d
  · intro x h
    simpa using refined_deriv hn' (logPhase_deriv ha t (hp x h))
  · exact fun i x h => refined_slope_deriv hn' (hp x h) t i
  intro x h
  have hh := slope_upper ha.2.2 hX (refined_bounds hn h₀ hi h).1 t
  simp only [abs_div,abs_of_pos (pow_pos hn' _),mul_pow,slopeFloor]
  refine ⟨?_,?_,?_⟩
  · have hl := le_of_not_gt (he x h)
    unfold slopeFloor at hl
    rw [mul_right_comm (X^(d+1)),← div_div]
    exact div_le_div_of_nonneg_right hl (by positivity)
  · rw [← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (hh d).trans
    gcongr
    unfold slopeMajorant
    linarith [slopeCost_nonneg v (d+1)]
  · rw [← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (hh (d+1)).trans
    gcongr
    unfold slopeMajorant
    linarith [slopeCost_nonneg v d]

def sampledWave (N : ℕ) (φ : ℝ → ℝ) (n : ℕ) := wave φ ((n:ℝ)/N)

theorem sampledWave_disk (N : ℕ) (φ : ℝ → ℝ) (n : ℕ) : ‖sampledWave N φ n‖ ≤ 1 :=
  (wave_norm _ _).le

theorem refined_boxes {h l s N : ℕ} [NeZero h] (ha : Forms a b) (hX : 2*shiftRadius (beta a b) ≤ X)
    (hn : 0 < N) (hi : InScale (X*N) I) (ht : 2 ≤ (h:ℝ)) (hd : 0 < d)
    (hc : slopeMajorant (beta a b) (d+(s+1)) ≤ h)
    (hs : packingCost (beta a b) (d+(s+1)) < h)
    (hx : (h:ℝ)^(requiredPower k d) ≤ X)
    (hb : (h:ℝ)^(switchPower k d) ≤ momentSize (beta a b) t X * ((l:ℝ)/(X*N))^(s+1))
    (hu : momentSize (beta a b) t X ≤ (X*N)^d)
    (hl : (↑(h*l):ℝ) ≤ X*N/h) :
    ∑ n ∈ I, (pairedBox (fun _ => spaced h l) (s+1) (sampledWave N (logPhase a b t)) n).re ≤
      boxFactor k (s+1) * (X*N/h) := by
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge (beta a b)]
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hy := le_mul_of_one_le_right (zero_le_one.trans h₀) hn'
  have hx₀ := zero_lt_one.trans_le (h₀.trans hy)
  have ht₁ : 1 ≤ (h:ℝ) := by linarith
  have ht₀ := zero_lt_one.trans_le ht₁
  have hb₀ : 0 < momentSize (beta a b) t X := by
    by_contra! he
    exact (not_lt.mpr (hb.trans (mul_nonpos_of_nonpos_of_nonneg he (by positivity)))) (by positivity)
  have hc₀ := zero_le_one.trans (slopeMajorant_ge (beta a b) (d+(s+1)))
  obtain ⟨u,r,m,v⟩ := scale_hierarchy k d
  have hL := (pow_le_pow_right₀ ht₁ (((u.trans r).trans m).trans v)).trans hx
  have hh := ((le_self_pow₀ ht₁ (lossPower_pos k).ne').trans hL).trans hy
  have hbad := refined_packing ha.2.2 hX hn' hi hb₀ ht₁ hL (d+(s+1)) hs
  let p := fun n => (pairedBox (fun _ => spaced h l) (s+1) (sampledWave N (logPhase a b t)) n).re
  have hdisk := sampledWave_disk N (logPhase a b t)
  have hnon (n) : 0 ≤ p n := pairedBox_nonneg _ _ _ _
  have he (J : Finset ℕ) : ‖∑ n ∈ J, (p n:ℂ)‖ = ∑ n ∈ J, p n := by
    rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => hnon _)]
  rw [← he]
  refine le_trans (sparse_sum hi (by positivity) (by unfold meshCost; positivity :
      0 ≤ meshCost (X*N) h h l (s+1)) hbad ?_ ?_) ?_
  rotate_right
  · unfold meshCost boxFactor
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h' := (one_le_div ht₀).mpr hh
    rw [mul_div_assoc (9:ℝ),mul_div_assoc (2:ℝ)]
    linarith only [h',mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (s+1))]
  · intro n
    rw [Complex.norm_real,Real.norm_of_nonneg (hnon _)]
    exact pairedBox_disk _ _ hdisk _
  intro J _ hJ hg
  rw [he]
  have hw : Weight 1 (fun _ => 1) := ⟨fun _ => rfl,fun _ => norm_one.le⟩
  have hp := scaledJet.boxes hJ (h₀.trans hy) ht hd hc₀ hc (hx.trans hy) hb₀.le hb
    hu
    (hl.trans (div_le_self hx₀.le ht₁)) one_pos (by simpa using ht₁) hw
    (refined_log ha hX hn' hJ t h _ hg)
  simp only [one_mul] at hp
  exact hp

end
end AffineElliott
end
