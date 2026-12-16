module

public import AffineElliott.PolynomialSelection
public import AffineElliott.FlexibleMaximum

/-! # A fixed-model reduction for the power version of Lemma 10.2 -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Terminal
open Chowla.Ladder (R)
open Chowla.Direct (Geometry)
variable {D : Scene} {a b B C p q : ℝ} {s m d j : ℕ}

/-- A single geometry at logarithmic cost p accounts for many large blocks. -/
def CommonPeak (D : Scene) (s m : ℕ) (p : ℝ) : Prop :=
  ∃ d ≤ m, ∃ G : Geometry s d, D.Many (exp p) (NativeTest G D.h p)

theorem CommonPeak.mono (h : CommonPeak D s m p) (hle : p ≤ q) :
    CommonPeak D s m q := by
  obtain ⟨d,hd,G,hm⟩ := h
  refine ⟨d,hd,G,(hm.mono (exp_le_exp.mpr hle)).map ?_⟩
  rintro u f _ ⟨T,hT⟩
  exact ⟨T,hT.mono hle⟩

/-- The cost 3p covers the selection of blocks. The rest pays for the
choice of the common lattice, rational coordinates and observable. -/
theorem common_of_peak (w : D.Window a b B C) (hp : 1 ≤ p)
    (ht : 4 ≤ exp p) (hm : D.MassError (1/(exp p)^2))
    (hl : 1 / exp p < maximal D s m p) :
    CommonPeak D s m ((3+modelCost s m)*p) := by
  have he : D.Many ((exp p)^3) (Varies s m D.h p) := by
    by_contra hn
    exact hl.not_ge (peak_bound w (valid_varies s m D.h p) ht hm hn)
  let q := modelCost s m * p
  have h₀ : 0 ≤ q := mul_nonneg (by linarith only [modelCost_min s m]) (by linarith)
  have h₁ : (exp p)^3 * exp q = exp ((3+modelCost s m)*p) := by
    rw [← Real.exp_natCast_mul, ← exp_add]
    congr 1
    unfold q
    push_cast
    ring
  have h₂ : (exp p)^3 ≤ exp ((3+modelCost s m)*p) :=
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr h₀)).trans_eq h₁
  obtain ⟨d,hd,G,hG⟩ := polynomial_selection (Scene.y_pos w) hp le_rfl h₂ h₁.le he
  refine ⟨d,hd,G,hG.map ?_⟩
  rintro _ _ _ ⟨T,hT⟩
  exact ⟨T,hT.mono (by nlinarith only [hp])⟩

/-- A power bound on many tests sharing one geometry suffices for
the full supremum, with all costs independent of the size of the scene. -/
theorem power_of_common {F : Filter Scene} {β : ℝ}
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (hf : F ≤ scenes a b B C j) (hβ : 0 < β)
    (hne : ∀ᶠ D in F, ¬ CommonPeak D s m (β * R D.x)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ D in F,
      maximal D s m (log ((D.P:ℝ)^η)) ≤ 1/(D.P:ℝ)^η := by
  have hch := charge_pos 0
  have hmc : 0 < 3+modelCost s m := by linarith [modelCost_min s m]
  let α := min (a / charge 0) (β/(3+modelCost s m))
  have hα : 0 < α := by unfold α; positivity
  have hc : charge 0 * α ≤ a := by
    rw [mul_comm]
    exact (le_div_iff₀ hch).mp (min_le_left ..)
  have hd : (3+modelCost s m)*α ≤ β := by
    rw [mul_comm]
    exact (le_div_iff₀ hmc).mp (min_le_right ..)
  refine ⟨α/2,half_pos hα,?_⟩
  filter_upwards [hne, window.filter_mono hf, (power_mass ha hb hB hC j hα hc).filter_mono hf,
    ((power_large hα).comp (large_x.mono_left hf)).eventually_ge_atTop 4,
    (rad_tendsto.mono_left hf).eventually_ge_atTop (1/α)] with D hn hw hm ht hr
  have h₁ : 1 ≤ α * R D.x := by rw [mul_comm]; exact (div_le_iff₀ hα).mp hr
  have h₂ : maximal D s m (α * R D.x) ≤ 1/power D.x α := by
    by_contra! h
    have hbad := common_of_peak hw.1 h₁ ht hm h
    rw [← mul_assoc] at hbad
    exact hn (hbad.mono (mul_le_mul_of_nonneg_right hd (zero_le_one.trans hw.1.scale)))
  have hP := period_le_power hw.1 hα
  have hp : (0:ℝ) < D.P := by exact_mod_cast (show 0 < D.P by have := hw.1.posP; omega)
  exact (maximal_mono (zero_le_one.trans hw.1.large.le)
    ((log_le_iff_le_exp (by positivity)).mpr hP) s m).trans
      (h₂.trans (one_div_le_one_div_of_le (by positivity) hP))

end LastBlock

end
end AffineElliott
end
