module

public import AffineElliott.IndependentCycles

/-! # Exact independence of two coprime sets of primes -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M R S : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {w : ℕ → ℂ} {F G : Fin k → ℕ → ℂ}

theorem finiteMean_mul (ha : Forms a b) (hM : 0 < M)
    (hR : 0 < R) (hS : 0 < S) (hc : (M*R).Coprime S)
    (hw : Weight M w) (hF : ∀ j, BasedOn R (F j)) (hG : ∀ j, BasedOn S (G j))
    (hFG : ∀ j, BasedOn (R*S) (fun n => F j n * G j n)) :
    finiteMean a b M (R*S) w (fun j n => F j n * G j n) =
      finiteMean a b M R w F * finiteMean a b 1 S (fun _ => 1) G := by
  have hf := finiteMean_limit ha hM hR hw hF
  have hg := finiteMean_limit ha one_pos hS (Weight.unit 1) hG
  have h := finiteMean_limit ha hM (Nat.mul_pos hR hS) hw hFG
  have ht := ((hf.mul hg).sub h).norm
  have h₀ := (capCost_zero a b).const_mul 3
  rw [mul_zero] at h₀
  symm
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply le_of_tendsto_of_tendsto ht h₀
  refine Eventually.of_forall fun J => ?_
  let N := capPeriod M (R*S) J * formSize a b
  have hN : formSize a b ≤ N := Nat.le_mul_of_pos_left _
    (capPeriod_pos hM (Nat.mul_pos hR hS) _)
  have hd : capPeriod M R J * capPeriod 1 S J ∣ N := by
    have he : capPeriod M R J * capPeriod 1 S J = capPeriod M (R*S) J := by
      simp [capPeriod,mul_pow,mul_assoc]
    rw [he]
    exact dvd_mul_right _ _
  have hu := independent_cost ha hM hR hS hc hw hF hG J hN hd
  have hv := block_sample ha hM (Nat.mul_pos hR hS) hw hFG J hN (dvd_mul_right _ _)
  rw [norm_sub_rev] at hv
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hu hv).trans_eq (by ring))

theorem finiteMean_change (ha : Forms a b) (hM : 0 < M)
    (hR : 0 < R) (hS : 0 < S)
    (hw : Weight M w) (hF : ∀ j, BasedOn R (F j)) (hG : ∀ j, BasedOn S (G j))
    (he : ∀ j n, 0 < n → F j n = G j n) :
    finiteMean a b M R w F = finiteMean a b M S w G := by
  have ht := ((finiteMean_limit ha hM hR hw hF).sub (finiteMean_limit ha hM hS hw hG)).norm
  have h₀ := (capCost_zero a b).const_mul 2
  rw [mul_zero] at h₀
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply le_of_tendsto_of_tendsto ht h₀
  refine Eventually.of_forall fun J => ?_
  let N := capPeriod M R J * capPeriod M S J * formSize a b
  have hN : formSize a b ≤ N := Nat.le_mul_of_pos_left _
    (Nat.mul_pos (capPeriod_pos hM hR _) (capPeriod_pos hM hS _))
  have h₁ := block_sample ha hM hR hw hF J hN (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have h₂ := block_sample ha hM hS hw hG J hN (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hn : dyadicAverage a b N w F = dyadicAverage a b N w G := by
    have hfg : (fun j => positivePart (F j)) = (fun j => positivePart (G j)) := by
      funext j n
      simp only [positivePart]
      split
      · rfl
      · exact he j n (by omega)
    rw [dyadicAverage,dyadicAverage,hfg]
  rw [hn] at h₁
  rw [norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end
end AffineElliott
end
