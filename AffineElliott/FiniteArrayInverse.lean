module

public import AffineElliott.ShortWindows
public import AffineElliott.Sampling

/-! # A finite inverse theorem for a single distinguished array -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla (Signal)
open ErdosGRH
variable {s a₀ M : ℕ} {a : Fin s → ℕ} {b₀ : ℤ} {b : Fin s → ℤ} {δ : ℝ}

/-- A large affine correlation forces a single visible twist on the
distinguished array. Only fixed-prime identities are imposed on the other
arrays. Their forms may coincide. No multiplicativity is imposed at large
primes, and the phases need not be related between different sites. -/
theorem finite_array_inverse (hGRH : DirichletLNonvanishingRightOfHalf)
    (h₀ : 0 < a₀) (ha : ∀ j, 0 < a j) (hsep : ∀ j, (a₀:ℤ)*b j ≠ a j*b₀)
    (hM : 0 < M) (hδ : 0 < δ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ᶠ x : ℝ in atTop, ∀ (σ : Signal) (F : Fin s → Signal)
      (w : ℕ → ℂ) (I : Finset ℕ), InScale x I → Weight M w →
      ActsTo σ ((log x)^A) → (∀ j, ActsTo (F j) A) →
      δ*x ≤ ‖anchoredSum a₀ b₀ a b σ.value (fun j => (F j).value) w I‖ →
      LargeTwistAt x σ A := by
  by_contra! fail
  have bad (i : ℕ) : ∃ (x : ℝ) (σ : Signal) (F : Fin s → Signal) (w : ℕ → ℂ)
      (I : Finset ℕ), (i:ℝ)+1 ≤ x ∧ InScale x I ∧ Weight M w ∧
      ActsTo σ ((log x)^(i+1)) ∧ (∀ j, ActsTo (F j) ((i+1:ℕ):ℝ)) ∧
      δ*x ≤ ‖anchoredSum a₀ b₀ a b σ.value (fun j => (F j).value) w I‖ ∧
      ShortTestAt x σ (i+1) := by
    obtain ⟨x,⟨σ,F,w,I,hI,hw,hσ,hF,hcor,h⟩,hx⟩ :=
      ((fail (i+1) (by omega)).and_eventually (eventually_ge_atTop ((i:ℝ)+1))).exists
    exact ⟨x,σ,F,w,I,hx,hI,hw,hσ,hF,hcor,not_not.mp (mt large_iff_not_short.mpr h)⟩
  choose X σ F w I rows using bad
  have hx : Tendsto X atTop atTop :=
    tendsto_atTop_mono (fun i => (le_add_of_nonneg_right zero_le_one).trans (rows i).1)
      tendsto_natCast_atTop_atTop
  have hn : Tendsto (fun i : ℕ => i+1) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  have hs := short_limit (s:=σ) hx hn
    (Eventually.of_forall fun i => (rows i).2.2.2.1)
    (Eventually.of_forall fun i => (rows i).2.2.2.2.2.2)
  have hd (j : Fin s) := acts_to_fixed (s:=fun i => F i j)
    (tendsto_natCast_atTop_atTop.comp hn) (Eventually.of_forall fun i => (rows i).2.2.2.2.1 j)
  choose ψ hψ using hd
  obtain ⟨ω,hω⟩ := hs.fixed
  have ht := distinguished_sampling h₀ ha hsep hx
    (I:=I) (fun i => (rows i).2.1) hM (w:=w) (fun i => (rows i).2.2.1)
    (fun i => (σ i).bound) (hs.prefix hGRH) hω
    (F:=fun i j => (F i j).value) (ψ:=fun i j => ψ j i)
    (fun i j => (F i j).bound) hψ
  obtain ⟨i,h₁,h₂⟩ := ((negligible_of_tendsto hx ht (δ/2) (half_pos hδ)).and
    (hx.eventually_gt_atTop 0)).exists
  exact (mul_lt_mul_of_pos_right (half_lt_self hδ) h₂).not_ge
    ((rows i).2.2.2.2.2.1.trans h₁)

end
end AffineElliott
end
