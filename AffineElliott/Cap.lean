module

public import AffineElliott.ExceptionalPrimes

/-! # Exact periodicity outside high valuations -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {Q q R J n m : ℕ} {f : ℕ → ℂ}

/-- The cap is imposed only at the primes dividing Q. -/
def BelowCap (Q J n : ℕ) := ∀ p ∈ Q.primeFactors, ¬p^J ∣ n

theorem BelowCap.coprime (h : BelowCap Q J n) (hQ : 0 < Q) (hn : 0 < n) :
    (n / n.gcd (Q^J)).Coprime Q := by
  refine Nat.coprime_of_dvd fun p hp hd hq => ?_
  have h₂ := h p (Nat.mem_primeFactors.mpr ⟨hp,hq,hQ.ne'⟩)
  rw [hp.pow_dvd_iff_le_factorization hn.ne'] at h₂
  have h₃ : n.factorization p ≤ (Q^J).factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization (pow_pos hQ J).ne']
    exact dvd_trans (pow_dvd_pow _ (by omega : n.factorization p ≤ J)) (pow_dvd_pow_of_dvd hq J)
  have hd' := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n (Q^J)))
    (Nat.gcd_pos_of_pos_left _ hn)
  have h₄ := hp.factorization_pos_of_dvd hd'.ne' hd
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),Finsupp.tsub_apply,
    Nat.factorization_gcd hn.ne' (pow_pos hQ J).ne',Finsupp.inf_apply,inf_eq_left.mpr h₃,
    tsub_self] at h₄
  exact (lt_irrefl _ h₄)

theorem CharacterAway.stable [NeZero q] {χ : DirichletCharacter ℂ q}
    (he : CharacterAway Q χ f) (hf : CompleteDisk f) (hQ : 0 < Q) (hq : q ∣ Q)
    (hn : 0 < n) (hm : 0 < m) (hc : BelowCap Q J n) (h : n ≡ m [MOD Q^(J+1)]) :
    f n = f m := by
  let d := n.gcd (Q^J)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hn
  have hd' : d ∣ Q^J := Nat.gcd_dvd_right _ _
  have hdiv : d*Q ∣ Q^(J+1) := by rw [pow_succ]; exact Nat.mul_dvd_mul hd' (dvd_refl Q)
  have hn' : d ∣ n := Nat.gcd_dvd_left _ _
  have hm' : d ∣ m := (h.dvd_iff ((dvd_mul_right d Q).trans hdiv)).mp hn'
  have hg : n/d ≡ m/d [MOD Q] := by
    apply Nat.ModEq.mul_left_cancel' hd.ne'
    rw [Nat.mul_div_cancel' hn',Nat.mul_div_cancel' hm']
    exact h.of_dvd hdiv
  have h₁ := Nat.div_pos (Nat.le_of_dvd hn hn') hd
  have h₂ := Nat.div_pos (Nat.le_of_dvd hm hm') hd
  have h₃ : (n/d).Coprime Q := hc.coprime hQ hn
  have h₄ : (m/d).Coprime Q := hg.gcd_eq.symm.trans h₃
  have e := (ZMod.natCast_eq_natCast_iff _ _ q).mpr (hg.of_dvd hq)
  have ha := hf.2.2 _ _ hd h₁
  have hb := hf.2.2 _ _ hd h₂
  rw [Nat.mul_div_cancel' hn'] at ha
  rw [Nat.mul_div_cancel' hm'] at hb
  rw [ha,hb,he.unit hf h₁ h₃,he.unit hf h₂ h₄,e]

/-- Evaluate on a positive representative. This permits arbitrary values at zero
in the source function and leaves the cap error on a union of prime powers. -/
def periodicLift (R : ℕ) (f : ℕ → ℂ) (n : ℕ) := f (n%R+R)

theorem lift_periodic (R : ℕ) (f : ℕ → ℂ) : Function.Periodic (periodicLift R f) R := by
  intro x
  simp [periodicLift]

theorem lift_disk (hR : 0 < R) (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) :
    Weight R (periodicLift R f) :=
  ⟨lift_periodic _ _,fun _ => hf _ (by omega)⟩

theorem CharacterAway.lift [NeZero q] {χ : DirichletCharacter ℂ q}
    (he : CharacterAway Q χ f) (hf : CompleteDisk f) (hQ : 0 < Q) (hq : q ∣ Q)
    (hn : 0 < n) (hc : BelowCap Q J n) :
    periodicLift (Q^(J+1)) f n = f n := by
  have h₀ := pow_pos hQ (J+1)
  exact (he.stable hf hQ hq hn (by positivity : 0 < n%(Q^(J+1)) + Q^(J+1)) hc
    (by simp [Nat.ModEq])).symm

end
end AffineElliott
end
