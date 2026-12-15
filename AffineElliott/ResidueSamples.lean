module

public import AffineElliott.ListJoint

/-! # Exact uniform sampling on a residue class of a dyadic interval -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory

def dyadClass (I : Finset ℕ) (M r : ℕ) := I.filter fun n => n%M = r

variable {k M r : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {I : ℝ → Finset ℕ}

theorem dyadClass_sum (I : Finset ℕ) (M r : ℕ) :
    (∑ n ∈ I, classMask M r n) = ((dyadClass I M r).card : ℂ) := by
  simp [classMask, dyadClass]

theorem dyadClass_density (hr : r < M) (hi : FullIntervals I) :
    Tendsto (fun X : ℝ => ((dyadClass (I X) M r).card:ℂ) / (X:ℂ)) atTop (𝓝 (1/(M:ℂ))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop (a:=4*(M:ℝ)+2) tendsto_id)
  filter_upwards [hi, eventually_gt_atTop (0:ℝ)] with X hI hX
  have he := periodic_window (by omega : 0 < M) (class_weight M r) hX.le le_rfl le_rfl
    (show X ≤ 2*X by linarith) hI
  rw [dyadClass_sum, class_cycle hr, show 2*X-X=X by ring] at he
  rw [div_sub' (Complex.ofReal_ne_zero.mpr hX.ne'), norm_div, Complex.norm_real,
    Real.norm_of_nonneg hX.le]
  exact div_le_div_of_nonneg_right he hX.le

theorem dyadClass_nonempty (hr : r < M) (hi : FullIntervals I) :
    ∀ᶠ X in atTop, (dyadClass (I X) M r).Nonempty := by
  have hM : 0 < M := by omega
  have hh : 1/(M:ℂ) ≠ 0 := div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr hM.ne')
  filter_upwards [(dyadClass_density hr hi).eventually_ne hh] with X h
  apply Finset.card_pos.mp
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, zero_div] at h
  exact h rfl

def signedSystem (a : Fin k → ℕ) (b : Fin k → ℤ) (n : ℕ) (j : Fin k) :=
  signedList (lin (a j) (b j) n)

def systemLaw (a : Fin k → ℕ) (b : Fin k → ℤ) (J : Finset ℕ) :=
  sampleLaw J (signedSystem a b) (fun _ => 0)

theorem dyadClass_cylinder (a : Fin k → ℕ) (b : Fin k → ℤ) (A : Fin k → Probe SignedProfile)
    (J : Finset ℕ) (M r : ℕ) :
    joint a b (fullProbe A) (classMask M r) J =
      ((∑ n ∈ dyadClass J M r, cylinder A (signedSystem a b n)):ℝ) := by
  simp only [joint, dyadClass, sum_filter, Complex.ofReal_sum]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : n%M = r <;> simp [classMask, hn, fullProbe, cylinder, signedSystem]

theorem dyadClass_average (a : Fin k → ℕ) (b : Fin k → ℤ) (A : Fin k → Probe SignedProfile)
    {X : ℝ} (hX : 0 < X) {J : Finset ℕ} (hs : (dyadClass J M r).Nonempty) :
    (joint a b (fullProbe A) (classMask M r) J / (X:ℂ)) / ((dyadClass J M r).card / (X:ℂ)) =
    ((∫ z, cylinder A z ∂(systemLaw a b (dyadClass J M r) : Measure (Fin k → SignedProfile))):ℝ) := by
  rw [dyadClass_cylinder, div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr hX.ne'),
    systemLaw, sampleLaw_integral hs, Complex.ofReal_div, Complex.ofReal_natCast]

end
end AffineElliott
end
