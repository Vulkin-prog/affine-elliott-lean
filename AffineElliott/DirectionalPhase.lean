module

public import AffineElliott.JointFormula
public import AffineElliott.PhaseWindow

/-! # Uniform macroscopic variation of every resonant class phase -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
variable {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {u : ι → ℤ}
    {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {v t : Fin k → ℝ}
    {x c B : ℝ} {X : ℕ → ℝ} {T : ℕ → Fin k → ℝ}

def lowerCost (k : ℕ) (B c : ℝ) := B * max 1 c⁻¹ ^ k

theorem shrink_resonance (h : Resonance v t x B) (hB : 0 ≤ B) (hc : 0 < c) (hx : 0 < x) :
    Resonance v t (x*c) (lowerCost k B c) := by
  intro l
  refine (h l).trans ?_
  have hh : (c⁻¹)^l.val ≤ max 1 c⁻¹ ^ k :=
    (pow_le_pow_left₀ (by positivity) (le_max_right 1 c⁻¹) _).trans
      (pow_le_pow_right₀ (le_max_left ..) l.isLt.le)
  unfold lowerCost
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hB) (by positivity))
  rw [mul_pow,inv_pow]
  apply le_of_eq
  field_simp

def drift (v : Fin k → ℝ) (B c : ℝ) :=
  slopeCost v 0 * (k*lowerCost k B c) / c

theorem phase_drift (ha : Forms a b) (h : Resonance (beta a b) t x B)
    (hB : 0 ≤ B) (hc : 0 < c) (hx : 0 < x) (hl : 2*shiftRadius (beta a b) ≤ x*c)
    {r s : ℝ} (hr : c ≤ r) (hs : c ≤ s) :
    ‖wave (logPhase a b t) (x*r) - wave (logPhase a b t) (x*s)‖ ≤
      drift (beta a b) B c * |r-s| := by
  let D := slopeCost (beta a b) 0 * (k*lowerCost k B c) / (x*c)
  have hd (y : ℝ) (hy : y ∈ Set.Ici (x*c)) :
      ‖logSlope (beta a b) t 0 y‖ ≤ D := by
    rw [Real.norm_eq_abs]
    refine (slope_upper ha.2.2 hl hy t 0).trans ?_
    rw [pow_one]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((shrink_resonance h hB hc hx).total (mul_pos hx hc)) (slopeCost_nonneg ..)) (by positivity)
  have hh := (convex_Ici (x*c)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=logPhase a b t) (fun y hy => (logPhase_deriv ha t (translate_pos hl hy)).hasDerivWithinAt)
    hd (show x*s ∈ Set.Ici (x*c) from mul_le_mul_of_nonneg_left hs hx.le)
      (show x*r ∈ Set.Ici (x*c) from mul_le_mul_of_nonneg_left hr hx.le)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_pos hx] at hh
  refine (wave_diff ..).trans (hh.trans_eq ?_)
  unfold D drift
  field_simp

def directional (u : ι → ℤ) (a : Fin k → ℕ) (b : Fin k → ℤ) (t : Fin k → ℝ)
    (x : ℝ) (z : ι → ℝ) := wave (logPhase a b t) (x * form u z)

theorem direction_waves (hK : Body K) (hu : Positive K u) (ha : Forms a b) (hB : 0 ≤ B)
    (hX : Tendsto X atTop atTop)
    (hr : ∀ᶠ i in atTop, Resonance (beta a b) (T i) (X i) B) :
    Waves K (fun i => directional u a b (T i) (X i)) := by
  obtain ⟨c,C,hc,hh⟩ := hu.band hK
  have hc' := half_pos hc
  have ht := hX.atTop_mul_const hc'
  have he := ht.eventually_ge_atTop (2 * shiftRadius (beta a b))
  constructor
  · filter_upwards [he,hX.eventually_gt_atTop 0] with i hi hx
    refine ⟨?_,fun z => (wave_norm _ _).le,?_⟩
    · unfold directional wave logPhase form dotProduct
      fun_prop
    intro z hz
    have hm := mul_le_mul_of_nonneg_left ((half_lt_self hc).le.trans (hh z hz).1) hx.le
    have hd := (logPhase_deriv ha (T i) (translate_pos hi hm)).continuousAt
    have h := hd.comp_of_eq (continuousAt_const.mul (form_continuous u).continuousAt) rfl
    exact (h.ofReal.mul continuousAt_const).cexp
  intro z hz l hl y hy
  have hf := ((form_continuous u).continuousAt.tendsto.comp hy)
  have hs : Tendsto (fun i => drift (beta a b) B (c/2) * |form u (y i) - form u z|)
      atTop (𝓝 0) := by
    simpa using ((hf.sub_const (form u z)).abs.const_mul (drift (beta a b) B (c/2)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hs
  have hz' := (half_lt_self hc).trans_le (hh z hz).1
  filter_upwards [hl.eventually hr,hl.eventually he,hl.eventually (hX.eventually_gt_atTop 0),
    hf.eventually (le_mem_nhds hz')] with i hi hi' hx hy'
  exact phase_drift ha hi hB hc' hx hi' hy' hz'.le

end Directions

end
end AffineElliott
end
