module

public import AffineElliott.CompactSeparation
public import AffineElliott.SlowDetection
public import AffineElliott.ClassCharacters

/-! # Uniform subtraction at one slowly growing site without a zero-free hypothesis -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {s : PhaseSite} {c : Candidate} {b : ℕ} {ψ : DirichletCharacter ℂ b}
  {X x y t δ r : ℝ} {H : ℕ → ℂ}
variable {K : ℝ}

theorem Aligned.transport {d : Candidate} (h : Aligned c.χ d.χ)
    (ha : Aligned d.χ ψ) : Aligned c.χ ψ := by
  obtain ⟨e,he⟩ := h.unique c.primitive d.primitive
  cases c with
  | mk q hq χ hχ t =>
    cases d with
    | mk q' hq' χ' hχ' t' =>
      dsimp only at e he ha ⊢
      subst q'
      cases eq_of_heq he
      exact ha

def PhaseSite.asModel (s : PhaseSite) (z : ℝ) (c : Candidate) : PhaseSite :=
  ⟨s.cutoff,s.model z c.H,s.model z c.H,s.model_phase z c.phase,(s.model_phase z c.phase).1.2.1⟩

theorem PhaseSite.asModel_test (s : PhaseSite) (z : ℝ) (c : Candidate)
    (ψ : DirichletCharacter ℂ b) (x : ℝ) :
    tested ψ 0 x (s.asModel z c).value = tested ψ 0 x (s.model z c.H) := by
  simp only [asModel,PhaseSite.value,unmarked (s.model_phase z c.phase).1.disk,tested]
  exact sum_congr rfl fun n hn => by rw [positivePart,ite_eq_right (mem_Ioc.mp hn).1.ne']

theorem slow_subtraction [NeZero b] (ψ : DirichletCharacter ℂ b) (hr : 0 < r)
    (K : ℝ) (hδ : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, ∀ X : ℝ, y ≤ X →
    ∀ (s : PhaseSite) (c : Candidate), s.cutoff = y → BoundedFit s.f y c K →
      ‖tested ψ 0 (r*X) (s.residual X (slowSplit y) c.H)‖ ≤ δ*X := by
  obtain ⟨D,hD,hh⟩ := slow_detection ψ hr hδ
  obtain ⟨_,_,ha⟩ := slow_aligned ψ hr hδ
  have hk : 0 < fitCost 1 := by unfold fitCost;norm_num
  filter_upwards [hh,ha,slow_range,slowSplit_grows.eventually
    (compact_alignment (hD.trans (le_max_right K D))),loglog_grows.eventually_ge_atTop (K/fitCost 1),
    (tendsto_pow_atTop (by decide : 10 ≠ 0) |>.comp tendsto_log_atTop).eventually_ge_atTop K]
    with y he ht hs hsep hl ht' X hX s c hy hc
  obtain ⟨h₁,h₂,h₃⟩ := hc
  have hz := (hs s hy).nested.trans_eq hy
  have hp := (hs s hy).pos.trans_le hX
  have hw (v : PhaseSite) (hv : v.cutoff = y)
      (hf : ∀ p ∈ primes (slowSplit y), s.f p = v.f p)
      (hg : δ*X < ‖tested ψ 0 (r*X) v.value‖) :
      Aligned c.χ (ψ.ringHomComp (starRingEnd ℂ)) := by
    obtain ⟨d,ha',hd⟩ := he X hX v hv hg
    have hk : K ≤ max K D := le_max_left ..
    obtain ⟨hq,hu,hd'⟩ := hd.mono (le_max_right K D)
    have e := hsep s.f v.f s.phase.1 v.phase.1 hf _ _ c.pos d.pos (h₁.trans hk) hq
      c.χ d.χ c.t d.t (h₂.trans hk) hu
      ((distance_mono s.phase.1.disk c.χ c.t hz).trans (h₃.trans hk))
      ((distance_mono v.phase.1.disk d.χ d.t hz).trans hd')
    exact e.transport ha'
  by_cases h : Aligned c.χ (ψ.ringHomComp (starRingEnd ℂ))
  · exact (ht X hX s c hy h (h₂.trans ht') (h₃.trans ((div_le_iff₀' hk).mp hl))).2
  refine tested_bound (tested_subtract s _ X (slowSplit y) ψ 0 (r*X))
    (s.amplitude_bound _ c.phase hp) (le_of_not_gt fun e => h (hw s hy (fun _ _ => rfl) e)) ?_
  rw [← PhaseSite.asModel_test]
  refine le_of_not_gt fun e => h (hw (s.asModel (slowSplit y) c) hy ?_ e)
  intro p hp
  obtain ⟨hpr,hp'⟩ := (primes_mem (zero_le_one.trans (hs s hy).small)).mp hp
  exact (s.model_small c.phase hpr.pos hp').symm

end
end AffineElliott
end
