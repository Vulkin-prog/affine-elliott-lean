module

public import AffineElliott.ParityMean
public import AffineElliott.PeriodicError
public import AffineElliott.ClassAffine

/-! # A single slowly increasing observation in fixed progressions -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH

variable {X : ℕ → ℝ} {s : ℕ → PhaseSite} {e : Bool} {r : ℝ} {q a : ℕ}

theorem slow_classes (hGRH : DirichletLNonvanishingRightOfHalf)
    (hX : Tendsto X atTop atTop) (hy : Tendsto (fun i => (s i).cutoff) atTop atTop)
    (hu : ∀ᶠ i in atTop, (s i).cutoff ≤ X i) (hf : ∀ i, (s i).f = parityPhase e) :
    ClassPrefixes X (fun i => (s i).noise e (X i)) := by
  apply class_prefixes hX (noise_fixed hy hf) (fun _ => slow_unrestricted hGRH hX hy hu hf)
  intro q hq χ hχ r hr
  let _ : NeZero q := ⟨hq.ne'⟩
  have h := slow_twist hX hy hu (parity_phase e).1 (fun i => (s i).bounded)
    (parity_evades hGRH e (Or.inr hχ)) hr
  have hh : negligible X (fun i =>
      (s i).parityMean e (X i) * ∑ n ∈ Ioc 0 ⌊r*X i⌋₊, χ n) := by
    apply negligible_of_bound hX (K:=4*q)
    refine Eventually.of_forall fun i => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((s i).parity_bound e _)).trans (char_prefix hχ _)
  apply ((h.sub hh).scale 2⁻¹).congr
  refine Eventually.of_forall fun i => ?_
  rw [mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [PhaseSite.noise,PhaseSite.predict,positivePart,ite_eq_right (mem_Ioc.mp hn).1.ne',
    PhaseSite.value,hf]
  ring

theorem periodic_prefix (hX : Tendsto X atTop atTop) (hr : 0 < r)
    (hq : 0 < q) {w : ℕ → ℂ} (hw : Weight q w) :
    negligible X (fun i => (∑ n ∈ Ioc 0 ⌊r*X i⌋₊, w n) - ((r*X i:ℝ):ℂ) * cycle q w) := by
  apply negligible_of_bound hX (K:=4*q+1)
  filter_upwards [hX.eventually_gt_atTop 0] with i hx
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((⌊r*X i⌋₊:ℂ) * cycle q w) _).trans ?_
  apply add_le_add
  · have hh := periodic_sums hq hw 1 (⌊r*X i⌋₊+1) (by omega)
    rw [show Ico 1 (⌊r*X i⌋₊+1) = Ioc 0 ⌊r*X i⌋₊ by ext; simp; omega,
      sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero] at hh
    exact hh
  rw [← sub_mul,norm_mul,← Complex.ofReal_natCast,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (mul_pos hr hx).le))]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr (Nat.floor_le (mul_pos hr hx).le))
    (cycle_norm hq hw.2)).trans (by linarith [Nat.lt_floor_add_one (r*X i)])

def classMask (q a n : ℕ) : ℂ := if n%q = a then 1 else 0

theorem class_weight (q a : ℕ) : Weight q (classMask q a) := by
  constructor
  · intro n
    simp [classMask]
  intro n
  unfold classMask
  split <;> simp

theorem class_cycle (ha : a < q) : cycle q (classMask q a) = 1 / (q:ℂ) := by
  rw [cycle]
  congr 1
  have he : ∀ n ∈ range q, classMask q a n = if n = a then 1 else 0 :=
    fun n hn => by simp [classMask,Nat.mod_eq_of_lt (mem_range.mp hn)]
  rw [sum_congr rfl he]
  simp [ha]

/-- The factor 1/q includes all nonunit classes. The error is measured before
division by rX, which is equivalent for each fixed positive r. -/
theorem slow_progression (hGRH : DirichletLNonvanishingRightOfHalf)
    (hX : Tendsto X atTop atTop) (hy : Tendsto (fun i => (s i).cutoff) atTop atTop)
    (hu : ∀ᶠ i in atTop, (s i).cutoff ≤ X i) (hf : ∀ i, (s i).f = parityPhase e)
    (ha : a < q) (hr : 0 < r) :
    negligible X (fun i => classSum (s i).value (r*X i) q a -
      ((r*X i:ℝ):ℂ)/q * (s i).parityMean e (X i)) := by
  have hq := (Nat.zero_le a).trans_lt ha
  have h := slow_classes hGRH hX hy hu hf q hq a ha r hr
  have hh := (periodic_prefix hX hr hq (class_weight q a)).mul_bound (K:=1)
    (G:=fun i => (s i).parityMean e (X i))
    (Eventually.of_forall fun i => (s i).parity_bound _ _)
  apply (negligible_add (h.scale 2) hh).congr
  refine Eventually.of_forall fun i => ?_
  rw [class_cycle ha,classSum,classSum]
  have he : ∀ n ∈ Ioc 0 ⌊r*X i⌋₊, (s i).noise e (X i) n =
      ((s i).value n - (s i).parityMean e (X i))/2 := by
    intro n hn
    rw [PhaseSite.noise,PhaseSite.predict,positivePart,ite_eq_right (mem_Ioc.mp hn).1.ne']
  rw [sum_congr rfl (fun n hn => he n (mem_filter.mp hn).1),← sum_div,
    sum_sub_distrib,sum_const,nsmul_eq_mul]
  simp only [classMask,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  ring

end
end AffineElliott
end
