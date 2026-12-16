module

public import AffineElliott.Divergence
public import AffineElliott.Inverse
public import AffineElliott.FiniteMean

/-! # Uniform control of all exceptional primes in a large profinite mean -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M Q : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {δ : ℝ}
  {w : ℕ → ℂ} {F : Fin k → ℕ → ℂ}

/-- Sampling on arbitrarily large multiples of one period transfers a
lower bound to the ordinary mean. The scale can depend on the input,
whereas the loss in the lower bound does not. -/
theorem frequent_dyadic (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q)
    (hw : Weight M w) (hF : ∀ i, StableAt Q (F i)) (hδ : 0 < δ)
    (hd : δ ≤ ‖finiteMean a b M Q w F‖) :
    ∃ᶠ N : ℕ in atTop, δ/2 ≤ ‖dyadicAverage a b N w F‖ := by
  obtain ⟨J,hJ⟩ := (capCost_small a b (show 0 < δ/4 by positivity)).exists
  refine frequently_atTop.mpr fun n => ?_
  let N := (n + formSize a b) * capPeriod M Q J
  have hN : n + formSize a b ≤ N := Nat.le_mul_of_pos_right _ (capPeriod_pos hM hQ J)
  refine ⟨N,(Nat.le_add_right ..).trans hN,?_⟩
  have h₁ := stable_finiteMean_error ha hM hQ hw hF J
  rw [norm_sub_rev] at h₁
  have h₂ := stable_block_sample ha hM hQ hw hF J
    ((Nat.le_add_left _ n).trans hN) (dvd_mul_left ..)
  have h₃ := (norm_le_norm_sub_add (finiteMean a b M Q w F) (blockAverage a b M Q J w F))
  have h₄ := (norm_le_norm_sub_add (blockAverage a b M Q J w F) (dyadicAverage a b N w F))
  linarith

theorem dyadic_fit (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ N : ℕ in atTop, ∀ (w : ℕ → ℂ) (F : Fin k → ℕ → ℂ),
      Weight M w → (∀ i, MultiplicativeDisk (F i)) → δ ≤ ‖dyadicAverage a b N w F‖ →
      ∀ j, ∃ t : ℝ, |t| ≤ (N:ℝ)^k ∧ Close (F j) N K t := by
  obtain ⟨K,hK,h⟩ := inverse_at hGRH ha hM one_pos le_rfl _ hδ
  refine ⟨K,hK,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (amplification (beta a b) * K),
    eventually_ge_atTop 1] with N hn hu hn' w F hw hf hd j
  have hx : (1:ℝ) ≤ N := by exact_mod_cast hn'
  have hv := hn (Ico N (N+N)) (natural_scale N) F F hf (fun i => (hf i).2.1) w hw
    (fun _ => N) (fun _ => ⟨by rw [rpow_one,exp_log (by linarith)],le_rfl⟩)
  have he : markedSum a b F F (fun _ => N) w (Ico N (N+N)) =
      joint a b (fun i => positivePart (F i)) w (Ico N (N+N)) := by
    refine sum_congr rfl fun n _ => congrArg _ (prod_congr rfl fun i _ => ?_)
    rw [unmarked (hf i)]
  rw [dyadicAverage,norm_div,Complex.norm_natCast,le_div_iff₀ (by linarith)] at hd
  obtain ⟨t,ht,hc⟩ := hv (by rwa [he])
  refine ⟨t j,(height_bound ha.2.2 hx (by linarith) ht j).trans ?_,hc j⟩
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (N:ℝ)^(k-1))).trans_eq ?_
  rw [← pow_succ',Nat.sub_add_cancel ha.1]

/-- Consequence of the completed inverse theorem. There is no growth
restriction on the common modulus. A fixed twist with sublinear
squared distance in log log has uniformly bounded conductor and cost,
even on the exceptional primes and even beyond the sampling scale. -/
theorem uniform_block_rigidity (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ Q : ℕ, 0 < Q → ∀ (w : ℕ → ℂ) (F : Fin k → ℕ → ℂ),
      Weight M w → (∀ i, StableAt Q (F i)) → δ ≤ ‖finiteMean a b M Q w F‖ →
      ∀ j, ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        ∀ s : ℝ, ThinDistance (F j) (twist χ s) →
          (q:ℝ) ≤ K ∧ ∀ Y : ℝ, distSq (F j) (twist χ s) Y ≤ K := by
  obtain ⟨K,hK,h⟩ := dyadic_fit hGRH ha hM (half_pos hδ)
  refine ⟨K,hK,?_⟩
  intro Q hQ w F hw hF hd j q hq χ hχ s hs
  apply rigid_distance hGRH (hF j).1 hq hχ hs (D:=k)
  refine frequently_atTop.mpr fun x => ?_
  obtain ⟨N,hl,hn,hx⟩ := ((frequent_dyadic ha hM hQ hw hF hδ hd).and_eventually
    (h.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop x))).exists
  exact ⟨N,hx,hn w F hw (fun i => (hF i).1) hl j⟩

/-- Arbitrarily many primes of the common modulus may carry arbitrary
unit phases. Their total distance from the original primitive character
is bounded by the same constant as its conductor. -/
theorem uniform_conductor (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ Q : ℕ, 0 < Q → ∀ (w : ℕ → ℂ) (F : Fin k → ℕ → ℂ),
      Weight M w → (∀ i, BasedOn Q (F i)) → δ ≤ ‖finiteMean a b M Q w F‖ →
      ∀ j, ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        CharacterAway Q χ (F j) → (q:ℝ) ≤ K ∧ ∀ Y : ℝ, distSq (F j) (twist χ 0) Y ≤ K := by
  obtain ⟨K,hK,h⟩ := uniform_block_rigidity hGRH ha hM hδ
  refine ⟨K,hK,?_⟩
  intro Q hQ w F hw hF hd j q hq χ hχ hj
  exact h Q hQ w F hw (fun i => (hF i).stableAt) hd j q hq χ hχ 0
    (thin_of_bounded (exceptional_distance hQ (hF j).1 hj))

end
end AffineElliott
end
