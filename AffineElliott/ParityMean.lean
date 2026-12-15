module

public import AffineElliott.SlowMean
public import AffineElliott.SignTwist

/-! # The scalar and centered observable at one site -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH

variable {X : ℕ → ℝ} {s : ℕ → PhaseSite} {e : Bool} {r : ℝ}

def PhaseSite.parityMean (s : PhaseSite) (e : Bool) (x : ℝ) :=
  if e then (0:ℂ) else tmean 0 x (observe s.cutoff s.B)

def PhaseSite.predict (s : PhaseSite) (e : Bool) (x : ℝ) :=
  positivePart (fun _ => s.parityMean e x)

def PhaseSite.noise (s : PhaseSite) (e : Bool) (x : ℝ) (n : ℕ) :=
  (s.value n - s.predict e x n)/2

theorem PhaseSite.parity_bound (s : PhaseSite) (e : Bool) (x : ℝ) :
    ‖s.parityMean e x‖ ≤ 1 := by
  cases e
  · change ‖tmean 0 x (observe s.cutoff s.B)‖ ≤ 1
    rcases le_or_gt x 0 with hx|hx
    · simp [tmean_zero,Nat.floor_of_nonpos hx]
    exact tmean_bound _ hx (fun n hn => s.bounded _ (parts_pos _ hn).2)
  simp [parityMean]

theorem PhaseSite.predict_bound (s : PhaseSite) (e : Bool) (x : ℝ) (n : ℕ) :
    ‖s.predict e x n‖ ≤ 1 := by
  unfold predict positivePart
  split
  · simp
  exact s.parity_bound e x

theorem PhaseSite.noise_bound (s : PhaseSite) (e : Bool) (x : ℝ) (n : ℕ) :
    ‖s.noise e x n‖ ≤ 1 :=
  tested_bound (v:=s.value n) (a:=1) (w:=s.predict e x n)
    (by rw [one_mul]; rfl) norm_one.le (s.bound _) (s.predict_bound e x n)

theorem value_fixed (hy : Tendsto (fun i => (s i).cutoff) atTop atTop) :
    FixedDilations (fun i => (s i).value) (fun i => (s i).f) := by
  intro d hd
  filter_upwards [hy.eventually_ge_atTop d] with i he
  exact ⟨(s i).phase.2 d hd,fun _ hn => (s i).acts hd he hn⟩

theorem predict_fixed (hf : ∀ i, (s i).f = parityPhase e) :
    FixedDilations (fun i => (s i).predict e (X i)) (fun i => (s i).f) := by
  intro d hd
  refine Eventually.of_forall fun i => ⟨(s i).phase.2 d hd,fun n hn => ?_⟩
  cases e <;> simp [PhaseSite.predict,PhaseSite.parityMean,positivePart,hn.ne',
    (mul_pos hd hn).ne',hf i,parityPhase]

theorem noise_fixed (hy : Tendsto (fun i => (s i).cutoff) atTop atTop)
    (hf : ∀ i, (s i).f = parityPhase e) :
    FixedDilations (fun i => (s i).noise e (X i)) (fun i => (s i).f) := by
  intro d hd
  filter_upwards [value_fixed hy d hd,predict_fixed (X:=X) hf d hd] with i h h'
  refine ⟨h.1,fun n hn => ?_⟩
  rw [PhaseSite.noise,h.2 _ hn,h'.2 _ hn,← mul_sub,mul_div_assoc]
  rfl

theorem slow_unrestricted (hGRH : DirichletLNonvanishingRightOfHalf)
    (hX : Tendsto X atTop atTop) (hy : Tendsto (fun i => (s i).cutoff) atTop atTop)
    (hu : ∀ᶠ i in atTop, (s i).cutoff ≤ X i) (hf : ∀ i, (s i).f = parityPhase e)
    (hr : 0 < r) :
    negligible X (fun i => ∑ n ∈ Ioc 0 ⌊r*X i⌋₊, (s i).noise e (X i) n) := by
  cases e
  · let z i := (s i).parityMean false (X i)
    have hh : negligible X (fun i => (((r*X i:ℝ):ℂ) - (⌊r*X i⌋₊:ℂ)) * z i) := by
      apply negligible_of_bound hX (K:=1)
      filter_upwards [hX.eventually_gt_atTop 0] with i hx
      rw [norm_mul,← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (Nat.floor_le (mul_pos hr hx).le))]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr (Nat.floor_le (mul_pos hr hx).le))
        ((s i).parity_bound false _)).trans (by linarith [Nat.lt_floor_add_one (r*X i)])
    have h := slow_mean hX hy hu (fun i => (s i).bounded) hr
    apply ((negligible_add h hh).scale 2⁻¹).congr
    refine Eventually.of_forall fun i => ?_
    have he : ∀ n ∈ Ioc 0 ⌊r*X i⌋₊, (s i).noise false (X i) n =
        (observe (s i).cutoff (s i).B n - z i)/2 := by
      intro n hn
      simp only [PhaseSite.noise,PhaseSite.value,marked,hf i,parityPhase,Bool.false_eq_true,
        ite_false,PhaseSite.predict,positivePart,ite_eq_right (mem_Ioc.mp hn).1.ne',one_mul]
      rfl
    rw [sum_congr rfl he,← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
    simp only [z,PhaseSite.parityMean,Bool.false_eq_true,ite_false]
    ring
  have h := slow_twist hX hy hu (parity_phase true).1 (fun i => (s i).bounded)
    (parity_evades hGRH (χ:=(1:DirichletCharacter ℂ 1)) true (Or.inl rfl)) hr
  apply (h.scale 2⁻¹).congr
  refine Eventually.of_forall fun i => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp [PhaseSite.noise,PhaseSite.value,hf i,PhaseSite.predict,positivePart,
    PhaseSite.parityMean,Subsingleton.elim (n:ZMod 1) 1,div_eq_inv_mul]

end
end AffineElliott
end
