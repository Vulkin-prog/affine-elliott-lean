module

public import AffineElliott.SeparatedMoments

/-! # Vanishing local Gowers norms from separated moments of fixed order -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open OAI.Erdos3
open scoped BigOperators

theorem real_sum_expect {B ι : Type*} [Fintype B] (I : Finset ι) (F : ι → B → ℝ) :
    (∑ x ∈ I, 𝔼 i, F x i) = 𝔼 i, ∑ x ∈ I, F x i := by
  simp only [Fintype.expect_eq_sum_div_card, ← sum_div]
  rw [sum_comm]

theorem pair_expect_diagonal {h : ℕ} [NeZero h] {f : Fin h → Fin h → ℝ} {c z : ℝ}
    (hc : 0 ≤ c) (hd : ∀ i, f i i ≤ z) (hoff : ∀ i j, i ≠ j → f i j ≤ c) :
    (𝔼 i, 𝔼 j, f i j) ≤ c + z / h := by
  apply Finset.expect_le univ_nonempty
  intro i _
  have hbound (j : Fin h) : f i j ≤ c + if i = j then z else 0 := by
    split
    · subst j
      exact (hd _).trans (le_add_of_nonneg_left hc)
    · rw [add_zero]
      exact hoff _ _ (by assumption)
  refine (Finset.expect_le_expect (s := univ) fun j _ => hbound j).trans_eq ?_
  rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card]
  simp

def digitBox (D h total d : ℕ) := digitStep D h (total - 1 - d)

variable {D : ℕ} {X : ℕ → ℝ} {V : ℕ → ℕ → ℂ} {L δ : ℝ}

/-- Every off-diagonal pair doubles the number of distinct factors.
Diagonals cost at most one fraction 1/h per direction. -/
theorem digitBox_sum (hX : Tendsto X atTop atTop) (hL : 0 ≤ L)
    (hb : ∀ᶠ i in atTop, ∀ x, ‖V i x‖ ≤ L) (h : ℕ) [NeZero h] (s r : ℕ)
    (hv : SeparatedMoments (D*h^r) X V) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, (∑ x ∈ closedDyad (X i),
      (pairedBox (digitBox D h (r+s)) s (V i) x).re) ≤
      (δ + 2*s*L^(2^s)/h)*X i := by
  induction s generalizing V r L with
  | zero =>
    filter_upwards [hv.single δ hδ] with i hi
    simp only [pairedBox, ← Complex.re_sum, Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero]
    exact (Complex.re_le_norm _).trans hi
  | succ s ih =>
    let u := digitStep D h r
    let v := digitBox D h (r+(s+1))
    let F (a b : Fin h) (i : ℕ) (x : ℕ) := (pairedBox v s (pairShift u (V i) a b) x).re
    let c := δ + 2*s*L^(2^(s+1))/h
    have hoff : ∀ᶠ i in atTop, ∀ a b : Fin h, a ≠ b →
        (∑ x ∈ closedDyad (X i), F a b i x) ≤ c * X i := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
      by_cases hab : a = b
      · exact Eventually.of_forall fun _ hn => (hn hab).elim
      have hh : ∀ᶠ i in atTop, ∀ x, ‖pairShift u (V i) a b x‖ ≤ L*L :=
        hb.mono fun i hi => pairShift_bound u hi a b
      have hu := ih (mul_nonneg hL hL) hh (r+1) (hv.digit a b hab)
      rw [show r+1+s = r+(s+1) by omega, ← sq, ← pow_mul, ← pow_succ'] at hu
      exact hu.mono fun _ h' _ => h'
    filter_upwards [hoff, hb, hX.eventually_ge_atTop 1] with i hi hbi hx
    have hd (a : Fin h) :
        (∑ x ∈ closedDyad (X i), F a a i x) ≤ 2*X i * L^(2^(s+1)) := by
      refine (sum_le_card_nsmul _ _ (L^(2^(s+1))) fun x _ => ?_).trans ?_
      · rw [pow_succ', pow_mul, sq]
        exact (Complex.re_le_norm _).trans
          (pairedBox_bound v _ (pairShift_bound u hbi a a) x)
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (closedDyad_card hx) (by positivity)
    have hvu : digitBox D h (r+(s+1)) s = u := by
      unfold digitBox u
      rw [show r+(s+1)-1-s = r by omega]
    simp only [pairedBox, hvu, expect_re, real_sum_expect]
    have hxi : 0 ≤ X i := by linarith
    refine (pair_expect_diagonal (by dsimp [c]; positivity : 0 ≤ c * X i) hd hi).trans_eq ?_
    dsimp [c]
    push_cast
    ring

theorem pairedBox_small (hX : Tendsto X atTop atTop) (hL : 0 ≤ L)
    (hb : ∀ᶠ i in atTop, ∀ x, ‖V i x‖ ≤ L) (s : ℕ)
    (hv : SeparatedMoments D X V) (hδ : 0 < δ) :
    ∃ h : ℕ, 0 < h ∧ ∀ᶠ i in atTop, (∑ x ∈ closedDyad (X i),
      (pairedBox (digitBox D h s) s (V i) x).re) ≤ δ*X i := by
  obtain ⟨h,hh⟩ := exists_nat_gt (2*s*L^(2^s)/(δ/2))
  have hp : 0 < h := Nat.cast_pos.mp ((by positivity : 0 ≤ 2*s*L^(2^s)/(δ/2)).trans_lt hh)
  have : NeZero h := ⟨hp.ne'⟩
  refine ⟨h,hp,?_⟩
  have h' := digitBox_sum (D:=D) hX hL hb h s 0 (by simpa using hv) (half_pos hδ)
  rw [zero_add] at h'
  filter_upwards [h', hX.eventually_ge_atTop 0] with i hi hx
  apply hi.trans
  apply mul_le_mul_of_nonneg_right _ hx
  have he : 2*s*L^(2^s) / h < δ/2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ (half_pos hδ)).mp hh]
  linarith

/-- The maximal interval Gowers part of Theorem 6.2. -/
theorem separated_local_gowers (hX : Tendsto X atTop atTop) {H : ℕ → ℕ}
    (hH : Tendsto H atTop atTop) (C : ℝ) (d : ℕ)
    (hb : ∀ᶠ i in atTop, ∀ x, ‖V i x‖ ≤ 2) (hv : SeparatedMoments D X V) :
    LocalSmall X H C (fun i => blockGowers (d+1) (V i)) := by
  apply localSmall_of_majorants hX hH (by norm_num : (0:ℝ) < 2)
    (hb.mono fun i hi a m _ _ => blockGowers_le_two d a m fun x _ => hi x)
  intro δ hδ
  refine ⟨blockDensity d * δ^(2^(d+1)), mul_pos (blockDensity_pos _) (by positivity), ?_⟩
  intro η hη
  obtain ⟨h, hp, hsum⟩ := pairedBox_small hX (by norm_num) hb (d+1) hv hη
  have : NeZero h := ⟨hp.ne'⟩
  let v := digitBox D h (d+1)
  refine ⟨2 * boxWidth v (d+1) * 2^(2^(d+1)), ?_⟩
  filter_upwards [hsum, hb] with i hi hbi
  refine ⟨fun x => (pairedBox v (d+1) (V i) x).re, pairedBox_nonneg _ _ _, hi, ?_⟩
  intro a m hm _ hlarge
  refine le_trans ?_ (blockGowers_pairedBox v d hbi a m hm)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hlarge.le _) (blockDensity_pos d).le)
      (Nat.cast_nonneg _)

end
end AffineElliott
end
