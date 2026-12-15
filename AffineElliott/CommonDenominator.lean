module

public import AffineElliott.PrimeSelections

/-! # Uniform closeness of the two denominators and stability of weak convergence -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory ErdosGRH

variable {k M r : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {I : ℝ → Finset ℕ}

theorem sampleLaw_close {Z : Type} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {v w : ℝ → ℕ → Z} {z : Z} {ν : ProbabilityMeasure Z}
    (ht : Tendsto (fun X => sampleLaw (I X) (v X) z) atTop (𝓝 ν))
    (hi : ∀ᶠ X in atTop, (I X).Nonempty)
    {e : ℝ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hc : ∀ᶠ X in atTop, ∀ n ∈ I X, dist (v X n) (w X n) ≤ e X) :
    Tendsto (fun X => sampleLaw (I X) (w X) z) atTop (𝓝 ν) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at ht ⊢
  intro f hb hf
  apply (ht f hb hf).congr_dist
  obtain ⟨L,hL⟩ := hf
  have h := he.const_mul (L:ℝ)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [hi,hc] with X hI hx
  rw [sampleLaw_integral hI, sampleLaw_integral hI, Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast,
    div_le_iff₀ (Nat.cast_pos.mpr hI.card_pos), ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hh : ∀ n ∈ I X, |f (v X n) - f (w X n)| ≤ L * e X := fun n hn => by
    rw [← Real.dist_eq]
    exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hx n hn) L.coe_nonneg)
  apply (sum_le_sum hh).trans_eq
  rw [sum_const, nsmul_eq_mul, mul_comm]

def commonSystem (a : Fin k → ℕ) (b : Fin k → ℤ) (X : ℝ) (n : ℕ) (j : Fin k) :
    SignedProfile :=
  let m := lin (a j) (b j) n
  (primeProfile X m,signReal (signBit m))

theorem common_close (ha : Forms a b) {J : Finset ℕ} {X : ℝ} (hi : InScale X J)
    (hx : (2*formSize a b:ℝ) < X) {n : ℕ} (hn : n ∈ J) :
    dist (signedSystem a b n) (commonSystem a b X n) ≤ (log 2 + log (formSize a b)) / log X := by
  let C := formSize a b
  have hC : 1 ≤ (C:ℝ) := by exact_mod_cast formSize_pos a b
  have hC' := zero_lt_one.trans_le hC
  have hx' : 2*(C:ℝ) < X := hx
  have hx₀ : 1 < X := by linarith
  have hp := zero_lt_one.trans hx₀
  have hL := log_pos hx₀
  have h₂ := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have hc := log_nonneg hC
  have hn' : 2*C < n := by exact_mod_cast hx'.trans_le (hi.2 n hn).1
  apply (dist_pi_le_iff (div_nonneg (add_nonneg h₂ hc) hL.le)).mpr
  intro j
  let m := lin (a j) (b j) n
  have hm : 1 < m := lin_large ha (by change C < n; omega) j
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans hm)
  have hlo : X ≤ 2 * (m:ℝ) := by
    apply (hi.2 n hn).1.trans
    have h := formSize_le a b j
    have h' := Nat.le_mul_of_pos_left n (ha.2.1 j)
    have hn'' : 2*formSize a b < n := hn'
    have he : n ≤ 2*m := by unfold m lin; rw [← Nat.cast_mul]; omega
    exact_mod_cast he
  have hhi : (m:ℝ) ≤ C * X := (Nat.le_floor_iff (by positivity : 0 ≤ (C:ℝ)*X)).mp
    (mem_Ioc.mp (lin_in_scale ha (by change (C:ℝ) ≤ X; linarith) hi n hn j)).2
  have h₁ := log_le_log hp hlo
  have h₂' := log_le_log hm' hhi
  rw [log_mul (by norm_num) hm'.ne'] at h₁
  rw [log_mul hC'.ne' hp.ne'] at h₂'
  change dist (primeList m, signReal (signBit m)) (primeProfile X m,signReal (signBit m)) ≤ _
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm, primeList_change hm,
    show log m/log X - 1 = (log m - log X)/log X by rw [sub_div, div_self hL.ne'],
    abs_div, abs_of_pos hL]
  apply div_le_div_of_nonneg_right _ hL.le
  change |log m - log X| ≤ log 2 + log C
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem common_law (hGRH : DirichletLNonvanishingRightOfHalf) (ha : Forms a b)
    (hr : r < M) (hi : FullIntervals I) :
    Tendsto (fun X => sampleLaw (dyadClass (I X) M r) (commonSystem a b X) (fun _ => 0))
      atTop (𝓝 (jointPD k)) := by
  apply sampleLaw_close (v := fun _ => signedSystem a b)
    (poisson_dirichlet_residue hGRH ha hr hi) (dyadClass_nonempty hr hi)
    (tendsto_const_nhds.div_atTop (a:=log 2 + log (formSize a b)) tendsto_log_atTop)
  filter_upwards [hi,eventually_gt_atTop (2*formSize a b:ℝ)] with X hI hx n hn
  exact common_close ha (hI.inScale le_rfl le_rfl) hx (mem_filter.mp hn).1

end
end AffineElliott
end
