module

public import AffineElliott.PrimeRecursion

/-! # A strict averaged contraction at the square-root logarithmic scale -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory

def listRate (X : ℝ) := √(1+log X)

def ListApprox (X : ℝ) : Prop := ∀ {K : ℝ} {f : Profile → ℝ},
  0 ≤ K → RLip K f → listRate X * |listMean X f - pdMean f| ≤ 64*K

variable {X K : ℝ} {p : ℕ} {f : Profile → ℝ}

theorem listRate_pos (hX : 1 ≤ X) : 0 < listRate X :=
  sqrt_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg hX))

theorem listRate_discount (hX : 1 < X) (hp : p ∈ ⌊X⌋₊.primesLE) :
    listRate X * (1-log p/log X) ≤ (1-log p/log X/2)*listRate (X/p) := by
  let r := 1 - log p/log X
  have hu := primeHeight hX hp
  have hr : 0 ≤ r := sub_nonneg.mpr hu.2
  have hr' : r ≤ 1 := sub_le_self _ hu.1
  have hs : √r ≤ 1-log p/log X/2 := by
    rw [sqrt_le_iff]
    exact ⟨by linarith [hu.2], by unfold r; nlinarith [sq_nonneg (log p/log X)]⟩
  have h : listRate X * √r ≤ listRate (X/p) := by
    have h₁ := (Nat.mem_primesLE.mp hp).2.pos
    have h₂ := log_pos hX
    unfold listRate
    rw [← sqrt_mul (by linarith : 0 ≤ 1+log X)]
    apply sqrt_le_sqrt
    rw [log_div (by linarith) (by positivity)]
    have he : log X*r = log X - log p := by
      unfold r
      rw [mul_sub, mul_one, mul_div_cancel₀ _ h₂.ne']
    linarith
  calc
    _ = √r * (listRate X * √r) := by rw [mul_left_comm, mul_self_sqrt hr]
    _ ≤ _ := mul_le_mul hs h (by unfold listRate; positivity) (by linarith [hu.2])

theorem list_discount_site (hX : 1 < X) (hp : p ∈ ⌊X⌋₊.primesLE)
    (hi : ListApprox (X/p)) (hk : 0 ≤ K) (hf : RLip K f) :
    listRate X * |listMean (X/p) (f ∘ stick (log p/log X)) -
      pdMean (f ∘ stick (log p/log X))| ≤ 64*K*(1-log p/log X/2) := by
  have hu := primeHeight hX hp
  have h := hi (mul_nonneg hk (sub_nonneg.mpr hu.2)) (hf.stick_comp hk hu.2)
  apply le_of_mul_le_mul_left _ (listRate_pos (prime_subscale hX.le hp).1)
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left h (listRate_pos hX.le).le).trans
  have ht := mul_le_mul_of_nonneg_left (listRate_discount hX hp)
    (show 0 ≤ 64*K by positivity)
  linarith

theorem list_discount_total (hX : 1 < X) (hl : 256 ≤ log X)
    (hi : ∀ p ∈ ⌊X⌋₊.primesLE, ListApprox (X/p)) (hk : 0 ≤ K) (hf : RLip K f) :
    listRate X * |(∑ p ∈ ⌊X⌋₊.primesLE, logWeight p * listMean (X/p) (f ∘ stick (log p/log X))) -
      primeQuadrature X (fun u => pdMean (f ∘ stick u))| ≤ 64*K*((7/8)*log X) := by
  rw [primeQuadrature, ← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (listRate_pos hX.le).le).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (prime_discount hX hl) (by positivity)))
  rw [primeQuadrature, mul_sum, mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hw := (logWeight_range (Nat.mem_primesLE.mp hp).2).1
  rw [← mul_sub, abs_mul, abs_of_nonneg hw, mul_left_comm, mul_left_comm (64*K)]
  exact mul_le_mul_of_nonneg_left (list_discount_site hX hp (hi p hp) hk hf) hw

theorem list_center (hX : 1 ≤ X) (hk : 0 ≤ K) (hf : RLip K f) :
    listMean X (fun x => f x - f 0) - pdMean (fun x => f x - f 0) =
      listMean X f - pdMean f := by
  have h : (⌊X⌋₊:ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.floor_pos.mpr hX)).ne'
  simp only [listMean, prefixR, pdMean, sum_sub_distrib, sum_const, Nat.card_Ioc,
    tsub_zero, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ h,
    integral_sub (hf.integrable_pd hk) (integrable_const _), integral_const,
    probReal_univ, one_smul, sub_sub_sub_cancel_right]

theorem list_short (hX : 1 ≤ X) (hl : log X < 256) (hk : 0 ≤ K) (hf : RLip K f)
    (h0 : f 0 = 0) : listRate X * |listMean X f - pdMean f| ≤ 64*K := by
  have hr : listRate X ≤ 32 := (sqrt_le_left (by norm_num : (0:ℝ) ≤ 32)).mpr (by linarith)
  have hu : |listMean X f| ≤ K := by
    rcases hX.eq_or_lt with rfl|h
    · simpa [listMean, prefixR, primeProfile, h0] using hk
    exact listMean_bound h hf hk h0
  have hb := (abs_sub _ _).trans (add_le_add hu (hf.pd_bound hk h0))
  exact (mul_le_mul hr hb (abs_nonneg _) (by norm_num)).trans_eq (by ring)

end
end AffineElliott
end
