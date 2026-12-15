module

public import Chowla.Terminal.Proof

/-! # Uniform marked mass at every subpower loss -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla
open Chowla.Terminal
open Chowla.Ladder (R)
open Chowla.Levels (Word)
open Chowla.Direct (Geometry Grid NativeWord)
open ErdosGRH
variable {a b B C : ℝ} {j s d k m u h : ℕ} {p q : ℝ} {D : Scene}

open Chowla.MarkedArithmetic Chowla.MarkedGraph

/-- The exponent j may be zero. The proof works for any fixed
power of log log log in the exponent of the saving. -/
theorem negligible_mass (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B)
    (hC : 0 < C) (j : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j, D.MassError (1/(rate D.x k)^2) := by
  obtain ⟨F,hF,hslide⟩ := uniform_joint
  filter_upwards [scene_bounds ha hb hB hC j,window,
    log_rad_tendsto.eventually (tests_pow 4 F (k*3) (by norm_num) hF (by omega))] with D h hw ht
  have hh : 0 < (D.h:ℝ) := zero_lt_one.trans_le
    (h.inner.ppos.trans (Nat.cast_le.mpr (h.order.trans h.width)))
  have he := hslide h.inner h.outer (Nat.cast_le.mpr h.order) h.separate j h.joint
    ht.zero_period h.psave (Nat.cast_le.mpr (h.order.trans h.width)) (exp_log hh).ge D.X
  unfold Scene.MassError
  simp only [massAt_sub,hw.2]
  rw [two_mul D.X]
  apply he.trans
  have hr := h.large.trans (le_self_pow₀ (by linarith [h.large] : 1 ≤ log (R D.x)) (by omega : k ≠ 0))
  have he' := exp_saving _ hr
  rw [← pow_mul] at he'
  unfold rate
  linarith only [mul_le_mul_of_nonneg_right he'
    (show (0:ℝ) ≤ D.X * (D.h:ℝ) by positivity)]

/-- Selection from an arbitrary test on each window, with a variable budget. -/
theorem many {M : ℕ → Word → Prop} {f : ℕ → Word} {T : ℝ}
    (hh : 0 < D.h) (hT : 1 ≤ T) (hm : D.MassError (1/T^2))
    (h : ∀ u ∈ Ico D.X (2*D.X), M u (f u) ∧
      Supported u D.h (f u) ∧ UnitTest (f u))
    (hl : (1/T^2)*D.X*D.h ≤ ∑ u ∈ Ico D.X (2*D.X), D.sizeAt u (f u)) :
    D.Many (4*T^2) M := by
  let _ : Signal := D.sig
  have ht := zero_lt_one.trans_le hT
  obtain ⟨V,hV,hd,hv,hg⟩ := select_blocks hh (by positivity)
    (fun u hu => (h u hu).2.2) hl hm
  refine ⟨by nlinarith,V,hv,?_,fun u hu => ?_⟩
  · change (1/T^2/4) * D.Y ≤ (V.card:ℝ) at hd
    field_simp at hd
    linarith
  obtain ⟨h₁,h₂⟩ := hg u hu
  obtain ⟨hf,hs,hb⟩ := h u (hV hu)
  refine ⟨f u,hf,hs,hb,h₂,?_⟩
  change 1/T^2/4 * D.h ≤ D.sizeAt u (f u) at h₁
  field_simp at h₁
  linarith

end LastBlock

end
end AffineElliott
end
