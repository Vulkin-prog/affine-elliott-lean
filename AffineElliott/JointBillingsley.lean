module

public import AffineElliott.ResidueSamples

/-! # Joint Poisson–Dirichlet convergence with independent fair Liouville signs -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory ErdosGRH

variable {k M r : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {I : ℝ → Finset ℕ}

/-- Corollary 6.1 with a fixed residue class. The endpoints may be included or excluded.
The state at each site consists of the entire ranked list in ℓ¹ together with the sign in ℝ.
The target is the product of PD(1) and the law giving mass 1/2 to each of ±1 at every site. -/
theorem poisson_dirichlet_residue (hGRH : DirichletLNonvanishingRightOfHalf) (ha : Forms a b)
    (hr : r < M) (hi : FullIntervals I) :
    Tendsto (fun X => systemLaw a b (dyadClass (I X) M r)) atTop (𝓝 (jointPD k)) := by
  apply cylinder_limit
  intro A
  have hM : 0 < M := by omega
  have hh : 1/(M:ℂ) ≠ 0 := div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr hM.ne')
  have hm := full_probe_limit hGRH ha hM (class_weight M r) hi A
  rw [class_cycle hr] at hm
  have ht := hm.div (dyadClass_density hr hi) hh
  rw [mul_div_cancel_left₀ _ hh, ← Complex.ofReal_prod] at ht
  have he := Complex.continuous_re.continuousAt.tendsto.comp ht
  rw [Complex.ofReal_re] at he
  rw [jointPD_integral]
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ), dyadClass_nonempty hr hi] with X hx hs
  simp only [Function.comp_apply, Pi.div_apply, dyadClass_average a b A hx hs, Complex.ofReal_re]

theorem poisson_dirichlet_intervals (hGRH : DirichletLNonvanishingRightOfHalf) (ha : Forms a b)
    (hi : FullIntervals I) : Tendsto (fun X => systemLaw a b (I X)) atTop (𝓝 (jointPD k)) := by
  have he (J : Finset ℕ) : dyadClass J 1 0 = J := by
    ext n
    simp [dyadClass, Nat.mod_one]
  simpa only [he] using poisson_dirichlet_residue hGRH ha (show 0 < 1 by decide) hi

/-- Corollary 6.1 for the closed dyadic interval with the intrinsic denominator at each site. -/
theorem poisson_dirichlet (hGRH : DirichletLNonvanishingRightOfHalf) (ha : Forms a b) :
    Tendsto (fun X => systemLaw a b (closedDyad X)) atTop (𝓝 (jointPD k)) := by
  exact poisson_dirichlet_intervals hGRH ha closedDyad_full

end
end AffineElliott
end
