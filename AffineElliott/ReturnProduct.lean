module

public import AffineElliott.LocalLoss
public import AffineElliott.ReturnScale

/-! # Persistence of the local product for all polylogarithmic cutoffs -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k p d : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {t : Fin k → ℝ}
    {X y z δ : ℝ}

theorem one_sub_lower {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) : exp (-(2*x)) ≤ 1-x := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := add_one_le_exp (2*x)
  nlinarith only [mul_nonneg hx (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right h (show 0 ≤ 1-x by linarith)]

theorem large_prime_lower (ha : Forms a b) (hp : p.Prime) (t : Fin k → ℝ)
    (hl : 4 * localCost a b ≤ p) :
    exp ((-4*localCost a b)*(1/(p:ℝ))) ≤ ‖primeMean a b p (fun i => arch (-t i))‖ := by
  have h := prime_wave_loss ha hp (t:=t) (δ:=2) (fun i =>
    (norm_sub_le _ _).trans (by rw [(arch_phase _).2 _ hp.pos,norm_one]; norm_num))
  have h₁ := norm_sub_norm_le (1:ℂ) (primeMean a b p (fun i => arch (-t i)))
  rw [norm_one,norm_sub_rev] at h₁
  have hc := localCost_pos ha
  have hp' := Nat.cast_pos (α:=ℝ) |>.mpr hp.pos
  rw [show -4*localCost a b*(1/(p:ℝ)) = -(2*(localCost a b*2/p)) by ring]
  apply (one_sub_lower (by positivity) ((div_le_iff₀ hp').mpr (by linarith))).trans
  linarith

theorem outer_product_lower (ha : Forms a b) (t : Fin k → ℝ) (hz : 1 < z)
    (hc : 4*localCost a b ≤ z) (hy : z ≤ y) (hu : y ≤ z^d) :
    exp (-8*localCost a b*d) ≤
      ‖∏ p ∈ primes y \ primes z, primeMean a b p (fun i => arch (-t i))‖ := by
  have hl := reciprocal_budget hz hy hu
  have h (p : ℕ) (hp : p ∈ primes y \ primes z) :
      exp ((-4*localCost a b)*(1/(p:ℝ))) ≤ ‖primeMean a b p (fun i => arch (-t i))‖ := by
    obtain ⟨hp,h⟩ := mem_sdiff.mp hp
    have pr := (mem_filter.mp hp).2
    have hh : z < p := lt_of_not_ge fun e =>
      h ((primes_mem (zero_le_one.trans hz.le)).mpr ⟨pr,e⟩)
    exact large_prime_lower ha pr t (hc.trans hh.le)
  rw [norm_prod]
  apply le_trans _ (prod_le_prod₀ (fun _ _ => (exp_pos _).le) h)
  rw [← exp_sum,← mul_sum,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hl (localCost_pos ha).le]

def Returns (X : ℝ) (t : Fin k → ℝ) : Prop :=
  ∀ p ∈ primes (returnCut X), ∀ i, ‖arch (t i) p - 1‖ ≤ returnError X

theorem waveProduct_near (ha : Forms a b) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, y ≤ X → y ≤ returnCut X →
      ∀ t : Fin k → ℝ, Returns X t → ‖waveProduct a b y t - 1‖ ≤ δ := by
  have hc := localCost_pos ha
  filter_upwards [mertens_twice,loglog_grows.eventually_ge_atTop (4*π*localCost a b/δ),
    loglog_grows.eventually_gt_atTop 0] with X hm hL hl y hy hy' t ht
  have h := prod_change (primes y) (f:=fun p => primeMean a b p (fun i => arch (-t i)))
    (g:=fun _ => 1) (fun p hp => finiteMean_bound ha one_pos (mem_filter.mp hp).2.pos (Weight.unit 1)
      (fun i => valuation_based _ ((arch_phase _).2 _ (mem_filter.mp hp).2.pos)))
    (fun _ _ => norm_one.le)
  rw [prod_const_one] at h
  apply h.trans
  calc
    _ ≤ localCost a b * returnError X * ∑ p ∈ primes y, 1/(p:ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      exact (prime_wave_loss ha (mem_filter.mp hp).2 (ht p (primes_mono hy' hp))).trans_eq (by ring)
    _ ≤ localCost a b * returnError X * (2*log (log X)) :=
      mul_le_mul_of_nonneg_left (hm y hy) (by unfold returnError; positivity)
    _ = 4*π*localCost a b / log (log X) := by unfold returnError; field_simp; ring
    _ ≤ δ := (div_le_iff₀ hl).mpr (by linarith [(div_le_iff₀ hδ).mp hL])

def survival (a : Fin k → ℕ) (b : Fin k → ℤ) (d : ℕ) := exp (-8*localCost a b*d) / 2

/-- A fixed power of log X can cost a bounded factor even though simultaneous
phase alignment need only reach log X times the square root of log log X. -/
theorem waveProduct_lower (ha : Forms a b) (d : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, y ≤ X → y ≤ (log X)^d →
      ∀ t : Fin k → ℝ, Returns X t → survival a b d ≤ ‖waveProduct a b y t‖ := by
  filter_upwards [waveProduct_near ha (by norm_num : (0:ℝ)<1/2),
    return_grows.eventually_gt_atTop 1,return_grows.eventually_ge_atTop (4*localCost a b),
    eventually_gt_atTop 1,loglog_grows.eventually_ge_atTop 1]
      with X h hz hc hx hl y hy hu t ht
  have h₁ (z) (hz : z ≤ X) (h' : z ≤ returnCut X) : 1/2 ≤ ‖waveProduct a b z t‖ := by
    have h₂ := norm_sub_norm_le (1:ℂ) (waveProduct a b z t)
    rw [norm_one,norm_sub_rev] at h₂
    linarith [h z hz h' t ht]
  unfold survival
  rcases le_total y (returnCut X) with he|he
  · have hh : exp (-8*localCost a b*d) ≤ 1 := exp_le_one_iff.mpr (by
      have := localCost_pos ha
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    exact (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 2)).trans (h₁ y hy he)
  have h₂ := outer_product_lower ha t hz hc he
    (hu.trans (pow_le_pow_left₀ (log_pos hx).le (log_le_return hx hl) d))
  rw [waveProduct,← prod_sdiff (primes_mono he),norm_mul,div_eq_mul_one_div]
  exact mul_le_mul h₂ (h₁ _ (he.trans hy) le_rfl) (by norm_num) (norm_nonneg _)

end
end AffineElliott
end
