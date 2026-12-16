module

public import AffineElliott.StrongConductor
public import AffineElliott.Observation
public import AffineElliott.SignTwist
public import AffineElliott.PrimeBudget

/-! # Sharpness at conductor one and the repeated-shift obstruction -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open DirichletCharacter ErdosGRH

/-- The factor two in the change of level cannot be reduced, even
when the primitive character is principal and the height is zero. -/
theorem factor_two_sharp {X : ℝ} (hX : 2 ≤ X) :
    ∃ b : ℕ, 0 < b ∧ ∃ χ : DirichletCharacter ℂ b, χ.conductor = 1 ∧
      0 < distSq liou (twist χ 0) X ∧
      distSq liou (twist χ.primitiveCharacter 0) X = 2 * distSq liou (twist χ 0) X := by
  obtain ⟨b,hb,hc,he⟩ := positiveCost_minimum liou Nat.one_pos 1 0 X
  let _ : NeZero b := ⟨hb.ne'⟩
  let χ := changeLevel hc (1 : DirichletCharacter ℂ 1)
  have hχ : χ.conductor = 1 := by
    unfold χ
    rw [conductor_changeLevel]
    exact (isPrimitive_def _).mp isPrimitive_one_level_one
  have hpos : ∀ p ∈ primes X,
      (1 - max 0 (liou p * conj (twist (1 : DirichletCharacter ℂ 1) 0 p)).re) / (p:ℝ) =
        1 / (p:ℝ) := by
    intro p hp
    have h := (mem_filter.mp hp).2
    rw [liou_prime h,level_one _ _ h.pos]
    simp [arch]
  refine ⟨b,hb,χ,hχ,?_,?_⟩
  · rw [he,positiveCost,sum_congr rfl hpos]
    refine sum_pos' (fun _ _ => by positivity) ⟨2,?_,by norm_num⟩
    exact (primes_mem (by linarith : 0 ≤ X)).mpr ⟨Nat.prime_two,by simpa⟩
  · rw [he,positiveCost,sum_congr rfl hpos,mul_sum]
    generalize χ.primitiveCharacter = ψ
    revert ψ
    rw [hχ]
    intro ψ
    refine sum_congr rfl fun p hp => ?_
    have h := (mem_filter.mp hp).2
    rw [liou_prime h,level_one _ _ h.pos]
    simp [arch]
    ring

/-- Taking the same shift twice prevents cancellation for every N,
although the whole growing-height test at any fixed threshold holds
for Liouville, even with imprimitive representatives of unbounded level. -/
theorem repeated_shift (hGRH : DirichletLNonvanishingRightOfHalf) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      (∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q, (χ.conductor:ℝ) ≤ A →
        ∀ t : ℝ, |t| ≤ A*N → A < distSq liou (twist χ t) N) ∧
      ∀ h : ℕ, (∑ n ∈ Icc 1 N, liou (n+h) * liou (n+h)) / (N:ℂ) = 1 := by
  have h := (strong_iff_conductor liou_phase.1.disk).mp (liouville_strong hGRH)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h A A 2 (by decide)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop A, eventually_gt_atTop 0]
    with N hw hn hp
  constructor
  · intro q hq χ hc t ht
    refine hw q hq χ hc t (ht.trans ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  · intro a
    have hv : ∀ n ∈ Icc 1 N, liou (n+a) * liou (n+a) = 1 := by
      intro n hn
      have hn' := (mem_Icc.mp hn).1
      rcases liou_sign (show 0 < n+a by omega) with he|he <;> rw [he] <;> norm_num
    rw [sum_congr rfl hv,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_one,
      div_self (by exact_mod_cast hp.ne')]

end
end AffineElliott
end
