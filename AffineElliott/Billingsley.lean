module

public import AffineElliott.PrimeDiscount

/-! # A self-contained quantitative Billingsley theorem for ordered prime factors -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {X K : ℝ} {f : Profile → ℝ}

theorem list_long (hX : 1 < X) (hl : 256 ≤ log X)
    (hi : ∀ p ∈ ⌊X⌋₊.primesLE, ListApprox (X/p)) (hk : 0 ≤ K)
    (hf : RLip K f) (h0 : f 0 = 0) :
    listRate X * |listMean X f - pdMean f| ≤ 64*K := by
  let A := ∑ p ∈ ⌊X⌋₊.primesLE, logWeight p * listMean (X/p) (f ∘ stick (log p/log X))
  let B := primeQuadrature X (fun u => pdMean (f ∘ stick u))
  have ha : |log X * listMean X f - A| ≤ 14*K := listMean_rec hX hf hk h0
  have hb : |B - log X * pdMean f| ≤ 42*K := pd_quadrature hX (by linarith) hk hf h0
  have hd : listRate X * |A-B| ≤ 64*K*((7/8)*log X) :=
    list_discount_total hX hl hi hk hf
  have hr : listRate X ≤ log X / 7 := by
    rw [listRate, sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  have hx := log_pos hX
  apply le_of_mul_le_mul_left _ hx
  rw [mul_left_comm, ← abs_of_pos hx, ← abs_mul, mul_sub, abs_of_pos hx]
  have htriangle := (abs_sub_le (log X * listMean X f) A (log X * pdMean f)).trans
    (add_le_add ha ((abs_sub_le A B _).trans (add_le_add le_rfl hb)))
  apply (mul_le_mul_of_nonneg_left htriangle (listRate_pos hX.le).le).trans
  linarith [mul_le_mul_of_nonneg_right hr hk]

theorem list_approx (hX : 1 ≤ X) : ListApprox X := by
  generalize he : ⌊X⌋₊ = N
  induction N using Nat.strong_induction_on generalizing X with
  | ind N ih =>
    intro K f hk hf
    let g := fun x => f x - f 0
    have hg : RLip K g := by
      intro x y
      simpa [g] using hf x y
    have h0 : g 0 = 0 := sub_self _
    rw [← list_center hX hk hf]
    rcases lt_or_ge (log X) 256 with hl|hl
    · exact list_short hX hl hk hg h0
    have hx : 1 < X := lt_of_le_of_ne hX (by rintro rfl; norm_num at hl)
    apply list_long hx hl _ hk hg h0
    intro p hp
    have h := prime_subscale hX hp
    intro C g hc hg
    exact ih _ (he ▸ h.2) h.1 rfl hc hg

/-- Uniform over all real Lipschitz observables, without a bound on their constant term.
The empirical mean uses the exact number of positive integers through the real endpoint X. -/
theorem billingsley_bound (hX : 1 ≤ X) (hk : 0 ≤ K) (hf : RLip K f) :
    |listMean X f - pdMean f| ≤ 64*K / √(1+log X) :=
  (le_div_iff₀ (listRate_pos hX)).mpr (by rw [mul_comm]; exact list_approx hX hk hf)

theorem listRate_tendsto : Tendsto listRate atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_log_atTop)

theorem billingsley (hk : 0 ≤ K) (hf : RLip K f) :
    Tendsto (fun X => listMean X f) atTop (𝓝 (pdMean f)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ (tendsto_const_nhds.div_atTop (a := 64*K) listRate_tendsto)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
  rw [Real.dist_eq]
  exact billingsley_bound hX hk hf

end
end AffineElliott
end
