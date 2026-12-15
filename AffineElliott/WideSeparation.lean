module

public import AffineElliott.PrimitiveFit

/-! # Twist separation for polynomially large moduli -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH Chowla.PrimeTwist

variable {A γ : ℝ} {q b : ℕ}

theorem char_nonunit (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : ¬n.Coprime q) :
    χ n = 0 := χ.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp hn)

/-- Both sides vanish on nonunits, so the product level need not be below the band. -/
theorem twist_quotient_all [NeZero q] [NeZero b] (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ b) (s t : ℝ) {n : ℕ} (hn : 0 < n) :
    twist (quotientChar χ ψ) (s-t) n = twist χ s n * conj (twist ψ t n) := by
  by_cases hc : n.Coprime (q*b)
  · exact twist_quotient χ ψ s t hn hc
  have h₀ := char_nonunit (quotientChar χ ψ) hc
  by_cases hq : n.Coprime q
  · have hb := char_nonunit ψ (fun e => hc (hq.mul_right e))
    simp [twist,h₀,hb]
  simp [twist,h₀,char_nonunit χ hq]

theorem polynomial_separation (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 1 ≤ A) (hγ : 0 < γ) :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, exp ((log X)^γ) ≤ y → y ≤ X →
    ∀ f g : ℕ → ℂ, CompleteDisk f → CompleteDisk g → (∀ p ∈ primes y, f p = g p) →
    ∀ (q b : ℕ) [NeZero q] [NeZero b], (q:ℝ) ≤ X^A → (b:ℝ) ≤ X^A →
    ∀ (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ b) (s t : ℝ),
    |s| ≤ X^A → |t| ≤ X^A →
    distSq f (twist χ s) y + distSq g (twist ψ t) y ≤ γ/16 * log (log X) →
    Aligned χ ψ ∧ |s-t| < 400 := by
  filter_upwards [eventually_ge_atTop 2,tendsto_log_atTop.eventually_ge_atTop 1,
    high_supply hγ (show (0:ℝ) < 44 by norm_num),
    dyadic_small hGRH (show 0 ≤ A+A by linarith)] with X hx hl h hdyad
  intro y hy hyX f g hf hg hag q b hq hb h₁ h₂ χ ψ s t hs ht hd
  by_contra! hbad
  have hor : quotientChar χ ψ ≠ 1 ∨ 400 ≤ |s-t| := by
    by_cases hχ : quotientChar χ ψ = 1
    · exact Or.inr (hbad (quotient_principal.mp hχ))
    exact Or.inl hχ
  have hm : (↑(q*b):ℝ) ≤ X^(A+A) := by
    rw [Nat.cast_mul,rpow_add (by linarith : 0 < X)]
    have hx₀ : 0 ≤ X := by linarith
    gcongr
  let P := (log X)^44
  have hy₀ := ((exp_pos _).trans_le hy).le
  have hc : 1 ≤ P := one_le_pow₀ hl
  have rep := high_repel hc hy₀ (twist_disk χ s) (twist_disk ψ t) (by
    intro D hd hD
    have hd' : D ≤ X := by linarith
    have hw := hdyad D hd hd' (q*b) hm (quotientChar χ ψ) (s-t)
      (difference_box hx hA hs ht) hor
    refine le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z‖) (sum_congr rfl ?_))) hw
    intro p hp
    exact (twist_quotient_all χ ψ s t (mem_dyadicPrimes.mp hp).2.2.pos).symm)
  have hv := high_difference (P:=P) hy₀ hf hg hag χ ψ s t
  have hm' := h y hy
  rw [show (44:ℝ) = (↑(44:ℕ):ℝ) by norm_num,rpow_natCast] at hm'
  change γ/2 * log (log X) + 3 < ∑ p ∈ highPrimes P y, 1/(p:ℝ) at hm'
  linarith

end
end AffineElliott
end
