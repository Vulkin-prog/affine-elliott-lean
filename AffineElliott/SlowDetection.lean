module

public import AffineElliott.SlowAligned

/-! # Bounded height from a large character mean at any divergent cutoff -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {s : PhaseSite} {c : Candidate} {b : ℕ} {ψ : DirichletCharacter ℂ b}
  {X x y t δ r : ℝ} {H : ℕ → ℂ}

/-- All three bounds use the same constant. -/
def BoundedFit (f : ℕ → ℂ) (y : ℝ) (c : Candidate) (K : ℝ) :=
  (c.q:ℝ) ≤ K ∧ |c.t| ≤ K ∧ distSq f (twist c.χ c.t) y ≤ K

theorem BoundedFit.mono {f : ℕ → ℂ} {K J : ℝ} (h : BoundedFit f y c K)
    (he : K ≤ J) : BoundedFit f y c J :=
  ⟨h.1.trans he,h.2.1.trans he,h.2.2.trans he⟩

theorem primitive_aligned (ψ : DirichletCharacter ℂ b) : Aligned ψ.primitiveCharacter ψ := by
  rw [Aligned,DirichletCharacter.changeLevel_trans ψ.primitiveCharacter ψ.conductor_dvd_level
    (dvd_mul_left b ψ.conductor),ψ.changeLevel_primitiveCharacter]

theorem slow_prefix_range_aux (hr : 0 < r) :
    ∀ᶠ X : ℝ in atTop, 0 < ⌊r*X⌋₊ ∧ log X / 2 ≤ log ⌊r*X⌋₊ := by
  filter_upwards [(tendsto_id.const_mul_atTop hr).eventually_ge_atTop 1,eventually_gt_atTop 0,
    tendsto_log_atTop.eventually_ge_atTop (2-2*log r)] with X h hx hl
  obtain ⟨h₁,h₂⟩ := log_floor_lower h
  change log (r*X) - 1 ≤ log ⌊r*X⌋₊ at h₂
  rw [log_mul hr.ne' hx.ne'] at h₂
  exact ⟨h₁,by linarith⟩

theorem cutoff_prefix (hr : 0 < r) (hδ : 0 < δ) :
    ∃ D : ℝ, ∀ᶠ y : ℝ in atTop, ∀ X : ℝ, y ≤ X →
    ∀ s : PhaseSite, s.cutoff = y → ∀ b : ℕ, ∀ ψ : DirichletCharacter ℂ b,
      δ*X < ‖tested ψ 0 (r*X) s.value‖ → ∃ t : ℝ, |t| ≤ (log y)^10 ∧
        distSq s.f (twist (ψ.ringHomComp (starRingEnd ℂ)) t) y ≤ D := by
  obtain ⟨U,hu,he,h⟩ := ((eventually_ge_atTop (2:ℝ)).and
    ((eventually_ge_atTop (264*r/δ)).and cutoff_inverse)).exists
  have hu' : 0 < U := by linarith
  refine ⟨7*log U,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (slow_prefix_range_aux hr)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1,tendsto_log_atTop.eventually_ge_atTop
    (U^8),cutoff_height U] with y hyn hy hl ht X hX s hs q ψ hh
  have hx := zero_lt_one.trans_le (hy.trans hX)
  have h₁ := hN X (hyn.trans hX)
  have ht' : log y / U ≤ log ⌊r*X⌋₊ :=
    (div_le_div₀ (log_nonneg (hy.trans hX)) (log_le_log (zero_lt_one.trans_le hy) hX)
      (by norm_num : (0:ℝ)<2) hu).trans h₁.2
  have hb : 264/U * ⌊r*X⌋₊ ≤ δ * X := by
    apply (mul_le_mul_of_nonneg_left (Nat.floor_le (mul_pos hr hx).le) (by positivity : 0 ≤ 264/U)).trans
    rw [← mul_assoc,div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hu').mpr
      (by linarith [(div_le_iff₀ hδ).mp he])) hx.le
  rw [PhaseSite.value,hs] at hh
  obtain ⟨t,he',hd⟩ := h _ _ hy hl h₁.1 ht' s.f s.B s.phase.1 s.bounded q ψ 0 (hb.trans_lt hh)
  rw [sub_zero] at hd
  exact ⟨t,he'.trans ht,hd⟩

theorem slow_detection [NeZero b] (ψ : DirichletCharacter ℂ b) (hr : 0 < r) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ y : ℝ in atTop, ∀ X : ℝ, y ≤ X →
    ∀ s : PhaseSite, s.cutoff = y → δ*X < ‖tested ψ 0 (r*X) s.value‖ →
    ∃ c : Candidate, Aligned c.χ (ψ.ringHomComp (starRingEnd ℂ)) ∧ BoundedFit s.f y c K := by
  obtain ⟨D,he⟩ := cutoff_prefix hr hδ
  obtain ⟨T,hT,ha⟩ := slow_aligned ψ hr hδ
  let χ : DirichletCharacter ℂ b := ψ.ringHomComp (starRingEnd ℂ)
  let L := D + 2 * ∑ p ∈ primes b, 1/(p:ℝ)
  let K := max (max (b:ℝ) T) L
  have hb : (b:ℝ) ≤ K := (le_max_left ..).trans (le_max_left ..)
  have hk : 0 < fitCost 1 := by unfold fitCost;norm_num
  refine ⟨K,(by exact_mod_cast NeZero.pos b : (1:ℝ) ≤ b).trans hb,?_⟩
  filter_upwards [he,ha,loglog_grows.eventually_ge_atTop (L/fitCost 1)]
    with y hi hA hL X hX s hs hh
  obtain ⟨t,ht,hd⟩ := hi X hX s hs b ψ hh
  let c : Candidate := ⟨χ.conductor,Nat.pos_of_ne_zero χ.conductor_ne_zero,
    χ.primitiveCharacter,χ.primitiveCharacter_isPrimitive,t⟩
  have hχ : Aligned c.χ χ := primitive_aligned χ
  have hd' : distSq s.f (twist c.χ c.t) y ≤ L :=
    (replace_primitive s.phase.1 χ le_rfl t y).trans (add_le_add_left hd _)
  have h' := hA X hX s c hs hχ ht (hd'.trans ((div_le_iff₀' hk).mp hL))
  have ht' : |c.t| < T := lt_of_not_ge fun e => hh.not_ge (h'.1 e)
  exact ⟨c,hχ,(Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos b) χ.conductor_dvd_level)).trans hb,
    ht'.le.trans ((le_max_right ..).trans (le_max_left ..)),hd'.trans (le_max_right ..)⟩

end
end AffineElliott
end
