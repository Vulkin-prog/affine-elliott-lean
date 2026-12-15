module

public import AffineElliott.CutoffInverse
public import AffineElliott.LiouvilleDistance
public import AffineElliott.FixedMean
public import AffineElliott.MomentGrid

/-! # Strong aperiodicity of Liouville and tests of rough observations by characters -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {q : ℕ} {χ : DirichletCharacter ℂ q}

/-- Test of one fixed character, allowing the height to grow with the prime cutoff. -/
def Evades (f : ℕ → ℂ) (χ : DirichletCharacter ℂ q) :=
  ∀ C : ℝ, ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, |t| ≤ X → C < distSq f (twist χ t) X

theorem liouville_strong (hGRH : DirichletLNonvanishingRightOfHalf) : Strong liou := by
  intro q hq χ C
  let _ : NeZero q := ⟨hq.ne'⟩
  filter_upwards [liouville_distance hGRH (A:=1) zero_le_one (α:=1) one_pos
    (by norm_num : (0:ℝ) < 1/2),eventually_ge_atTop (q:ℝ),eventually_gt_atTop 0,
    loglog_grows.eventually_gt_atTop (2*C)] with X h hq' hx hl t ht
  exact lt_of_lt_of_le (by linarith) (h X (by rw [rpow_one,exp_log hx]) le_rfl
    q (by rwa [rpow_one]) χ t (by rwa [rpow_one]))

theorem unit_phase : Phase (fun _ => 1) :=
  ⟨⟨rfl,fun _ _ => norm_one.le,fun _ _ _ _ => (one_mul _).symm⟩,fun _ _ => norm_one⟩

theorem unit_evades (hGRH : DirichletLNonvanishingRightOfHalf)
    [NeZero q] (hχ : χ ≠ 1) : Evades (fun _ => 1) χ := by
  intro C
  filter_upwards [polynomial_separation hGRH (A:=1) le_rfl (γ:=1) one_pos,
    eventually_ge_atTop (q:ℝ),eventually_ge_atTop 1,
    loglog_grows.eventually_ge_atTop (16*C)] with X hs hq' hx hl t ht
  have hx' := zero_lt_one.trans_le hx
  by_contra! h
  have hd : distSq (fun _ => 1) (twist (1 : DirichletCharacter ℂ 1) 0) X = 0 := by
    rw [level_one_distance]
    simp [distSq,arch]
  have hw := hs X (by rw [rpow_one,exp_log hx']) le_rfl _ _ unit_phase.1 unit_phase.1
    (fun _ _ => rfl) 1 q (by simpa) (by rwa [rpow_one]) 1 χ 0 t
    (by rw [abs_zero,rpow_one]; exact hx'.le) (by rwa [rpow_one]) (by linarith)
  obtain ⟨e,hh⟩ := hw.1.descend DirichletCharacter.isPrimitive_one_level_one
  exact hχ (hh.symm.trans (map_one _))

def parityPhase (e : Bool) : ℕ → ℂ := if e then liou else fun _ => 1

theorem parity_phase (e : Bool) : Phase (parityPhase e) := by
  cases e
  · exact unit_phase
  exact liou_phase

theorem parity_evades (hGRH : DirichletLNonvanishingRightOfHalf)
    [NeZero q] (e : Bool) (h : e = true ∨ χ ≠ 1) :
    Evades (parityPhase e) (χ.ringHomComp (starRingEnd ℂ)) := by
  cases e
  · exact unit_evades hGRH ((MulChar.ringHomComp_ne_one_iff (starRingEnd ℂ).injective).mpr
      (h.resolve_left (by decide)))
  exact liouville_strong hGRH q (NeZero.pos q) _

variable {X y : ℕ → ℝ} {f : ℕ → ℂ} {B : ℕ → ℕ → ℂ} {r : ℝ}

theorem scalar_scale (hX : Tendsto X atTop atTop) (hr : 0 < r) :
    Tendsto (fun i => r*X i) atTop atTop := hX.const_mul_atTop hr

theorem slow_prefix_range (hX : Tendsto X atTop atTop) (hr : 0 < r) :
    ∀ᶠ i in atTop, 0 < ⌊r*X i⌋₊ ∧ log (X i) / 2 ≤ log ⌊r*X i⌋₊ := by
  filter_upwards [(scalar_scale hX hr).eventually_ge_atTop 1,hX.eventually_gt_atTop 0,
    (tendsto_log_atTop.comp hX).eventually_ge_atTop (2-2*log r)] with i h hx hl
  obtain ⟨h₁,h₂⟩ := log_floor_lower h
  rw [log_mul hr.ne' hx.ne'] at h₂
  change 2 - 2*log r ≤ log (X i) at hl
  exact ⟨h₁,by linarith⟩

theorem slow_twist (hX : Tendsto X atTop atTop) (hy : Tendsto y atTop atTop)
    (hy' : ∀ᶠ i in atTop, y i ≤ X i) (hf : CompleteDisk f)
    (hB : ∀ i n, 0 < n → ‖B i n‖ ≤ 1)
    (hχ : Evades f (χ.ringHomComp (starRingEnd ℂ))) (hr : 0 < r) :
    negligible X (fun i => ∑ n ∈ Ioc 0 ⌊r*X i⌋₊, marked (y i) f (B i) n * χ n) := by
  intro ε hε
  obtain ⟨U,hu,he,h⟩ := ((eventually_ge_atTop (2:ℝ)).and
    ((eventually_ge_atTop (264*r/ε)).and cutoff_inverse)).exists
  have hu' : 0 < U := by linarith
  filter_upwards [hy.eventually_ge_atTop 1,hy.eventually (tendsto_log_atTop.eventually_ge_atTop (U^8)),
    hy',slow_prefix_range hX hr,hy.eventually (hχ (7*log U)),
    hy.eventually (cutoff_polylog U),hX.eventually_gt_atTop 0] with i hi hl hs hN hd hP hx
  have ht : log (y i) / U ≤ log ⌊r*X i⌋₊ :=
    (div_le_div₀ (log_nonneg (hi.trans hs)) (log_le_log (zero_lt_one.trans_le hi) hs)
      (by norm_num : (0:ℝ)<2) hu).trans hN.2
  have hb : 264/U * ⌊r*X i⌋₊ ≤ ε * X i := by
    apply (mul_le_mul_of_nonneg_left (Nat.floor_le (mul_pos hr hx).le) (by positivity : 0 ≤ 264/U)).trans
    rw [← mul_assoc,div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hu').mpr
      (by linarith [(div_le_iff₀ hε).mp he])) hx.le
  by_contra! hh
  obtain ⟨t,ht',h'⟩ := h _ _ hi hl hN.1 ht f (B i) hf (hB i) q χ 0
    (by simpa [twist] using hb.trans_lt hh)
  rw [sub_zero] at h'
  exact (hd t (ht'.trans hP)).not_ge h'

end
end AffineElliott
end
