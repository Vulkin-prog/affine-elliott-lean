module

public import AffineElliott.FiniteMean
public import AffineElliott.FullTwist

/-! # Lemma 5.1 via a second scale rather than local character sums -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {p q e k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {δ : ℝ}

/-- The local integrand at a positive integer. All contributions of the
other local characters at p may be absorbed into the free unit ξ. -/
def localValue (p : ℕ) (χ : DirichletCharacter ℂ q) (ξ : ℂ) (n : ℕ) : ℂ :=
  ξ^(n.factorization p) * χ (↑(n / p^n.factorization p) : ZMod q)

theorem localValue_phase (hp : p.Prime) [NeZero q] (hq : q ∣ p^e)
    (χ : DirichletCharacter ℂ q) {ξ : ℂ} (hξ : ‖ξ‖ = 1) : Phase (localValue p χ ξ) := by
  have h (n : ℕ) (hn : 0 < n) : ‖localValue p χ ξ n‖ = 1 := by
    have hc : (n / p^n.factorization p).Coprime q :=
      ((Nat.coprime_ordCompl hp hn.ne').symm.pow_right e).of_dvd_right hq
    rw [localValue,norm_mul,norm_pow,hξ,char_unit χ hc,one_pow,one_mul]
  refine ⟨⟨by simp [localValue],fun n hn => (h n hn).le,?_⟩,h⟩
  intro n m hn hm
  have hem : n*m / p^(n*m).factorization p =
      n / p^n.factorization p * (m / p^m.factorization p) := Nat.ordCompl_mul n m p
  simp only [localValue,hem]
  simp only [Nat.factorization_mul hn.ne' hm.ne',Finsupp.add_apply,pow_add,
    Nat.cast_mul,map_mul]
  ring

theorem localValue_away (hp : p.Prime) (he : 0 < e)
    (χ : DirichletCharacter ℂ q) (ξ : ℂ) : CharacterAway (p^e) χ (localValue p χ ξ) := by
  intro r hr h
  have hh : ¬p ∣ r := by
    intro hd
    have he' := (Nat.prime_dvd_prime_iff_eq hp hr).mp hd
    exact h (he' ▸ dvd_pow_self p he.ne')
  simp [localValue,Nat.factorization_eq_zero_of_not_dvd hh]

theorem localValue_based (hp : p.Prime) (he : 0 < e) (hq : q ∣ p^e)
    (χ : DirichletCharacter ℂ q) {ξ : ℂ} (hξ : ‖ξ‖ = 1) : BasedOn (p^e) (localValue p χ ξ) := by
  have h := Nat.pos_of_dvd_of_pos hq (pow_pos hp.pos e)
  let _ : NeZero q := ⟨h.ne'⟩
  exact ⟨localValue_phase hp hq χ hξ,q,h,hq,χ,localValue_away hp he χ ξ⟩

/-- A uniform positive lower bound for the local average bounds the largest
primitive prime power. Arbitrary fixed-period disk weights are allowed. -/
theorem local_conductor (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hδ : 0 < δ) :
    ∃ T : ℕ, ∀ p : ℕ, p.Prime → ∀ e : ℕ, 0 < e →
    ∀ (Q : Fin k → ℕ) (χ : ∀ j, DirichletCharacter ℂ (Q j)) (ξ : Fin k → ℂ),
    (∀ i, Q i ∣ p^e) → (∀ i, ‖ξ i‖ = 1) → ∀ j, Q j = p^e → (χ j).IsPrimitive →
    ∀ w : ℕ → ℂ, Weight M w →
    δ ≤ ‖finiteMean a b M (p^e) w (fun i => localValue p (χ i) (ξ i))‖ →
    p^e ≤ T := by
  obtain ⟨T,h⟩ := conductor_bound hGRH ha hM hδ 1
  refine ⟨T,?_⟩
  intro p hp e he Q χ ξ hQ hξ j hj hχ w hw hd
  have hv := h (Q j) (p^e) (by rw [hj]; exact pow_pos hp.pos e) hj.le
    (by rw [hj,pow_one]) w hw _ (fun i => localValue_based hp he (hQ i) (χ i) (hξ i))
    (χ j) hχ j (localValue_away hp he _ _) hd
  exact hj.ge.trans hv

end
end AffineElliott
end
