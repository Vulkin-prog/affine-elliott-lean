module

public import AffineElliott.AffineGrid

/-! # Proposition 2.2 for arbitrary positive slopes and integral offsets -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {s D a₀ m₀ M : ℕ} {a m : Fin s → ℕ} {b₀ : ℤ} {b : Fin s → ℤ}

/-- Unnormalized correlation with a distinguished first site. -/
def anchoredSum (a₀ : ℕ) (b₀ : ℤ) (a : Fin s → ℕ) (b : Fin s → ℤ)
    (f : ℕ → ℂ) (F : Fin s → ℕ → ℂ) (w : ℕ → ℂ) (I : Finset ℕ) :=
  ∑ n ∈ I, w n * f (lin a₀ b₀ n) * ∏ j, F j (lin (a j) (b j) n)

theorem clear_sum {I : Finset ℕ} {w f ω : ℕ → ℂ} {F ψ : Fin s → ℕ → ℂ}
    (hD : 0 < D) (hm₀ : 0 < m₀) (hc : m₀*a₀ = D) (hd : ∀ j, m j * a j = D)
    (hw : Weight M w) (hI : Set.OrdConnected (I:Set ℕ))
    (hp : ∀ n ∈ I, 0 < lin a₀ b₀ n) (hp' : ∀ j, ∀ n ∈ I, 0 < lin (a j) (b j) n)
    (he : ∀ n, 0 < n → f (m₀*n) = ω m₀ * f n)
    (he' : ∀ j n, 0 < n → F j (m j*n) = ψ j (m j) * F j n) :
    (∑ x ∈ progressionSpan D (m₀*b₀) I,
      shiftEntry (fun j => (m j:ℤ)*b j-m₀*b₀) f F (progressionWeight D (m₀*b₀) M w) x) =
      (ω m₀ * ∏ j, ψ j (m j)) * anchoredSum a₀ b₀ a b f F w I := by
  have ht (n) (hn : n ∈ I) : 0 < lin D (m₀*b₀) n := by
    rw [lin_clear hc (hp n hn)]
    exact Nat.mul_pos hm₀ (hp n hn)
  let g := fun x => f x * ∏ j, F j (translateN ((m j:ℤ)*b j-m₀*b₀) x)
  unfold anchoredSum shiftEntry
  simp_rw [mul_assoc (progressionWeight _ _ _ _ _)]
  rw [progression_sum hD hw ht hI g, mul_sum]
  apply sum_congr rfl
  intro n hn
  have h₁ (j) := translate_clear (hd j) (hp' j n hn) (ht n hn)
  have h₂ (j) := he' j _ (hp' j n hn)
  unfold g
  simp_rw [h₁,lin_clear hc (hp n hn),he _ (hp n hn),h₂,prod_mul_distrib]
  ring

/-- Proposition 2.2. The conclusion holds along every sequence of
scales tending to infinity. Only nonnegative shifts and prefixes of
the mixed moment hypothesis are used. The other roots may coincide
with each other, and the periodic weight may vary with the scale. -/
theorem distinguished_sampling
    (h₀ : 0 < a₀) (ha : ∀ j, 0 < a j) (hsep : ∀ j, (a₀:ℤ)*b j ≠ a j*b₀)
    {X : ℕ → ℝ} {I : ℕ → Finset ℕ} (hX : Tendsto X atTop atTop)
    (hI : ∀ k, InScale (X k) (I k))
    {w f ω : ℕ → ℕ → ℂ} {F ψ : ℕ → Fin s → ℕ → ℂ}
    (hM : 0 < M) (hw : ∀ k, Weight M (w k)) (hf : ∀ k n, ‖f k n‖ ≤ 1)
    (hm : PrefixMoments X f) (he : FixedDilations f ω)
    (hF : ∀ k j n, ‖F k j n‖ ≤ 1)
    (he' : ∀ j, FixedDilations (fun k => F k j) (fun k => ψ k j)) :
    Tendsto (fun k => anchoredSum a₀ b₀ a b (f k) (F k) (w k) (I k) / (X k:ℂ))
      atTop (𝓝 0) := by
  obtain ⟨D,m₀,m,hD,hm₀,hm',hc,hd⟩ := common_slopes h₀ ha
  let B := (m₀:ℤ)*b₀
  let h := fun j => (m j:ℤ)*b j-B
  have hn (j) : h j ≠ 0 := cleared_nonzero hD hc hd hsep j
  obtain ⟨C,hC,hr⟩ := grid_range hX hI hD B h
  let W := fun k => progressionWeight D B M (w k)
  have hW (k) : Weight (D*M) (W k) := progression_weight hD B (hw k)
  have hmain := shifted_sampling hX hf hm (Nat.mul_pos hD hM) hW he hF he' hn hC hr
  have h₁ : ∀ᶠ k in atTop, ∀ j, ∀ n ∈ I k, 0 < lin (a j) (b j) n :=
    eventually_all.mpr fun j => scale_positive hX hI (ha j) (b j)
  have h₂ : ∀ᶠ k in atTop, ∀ j, ‖ψ k j (m j)‖ = 1 ∧
      ∀ n, 0 < n → F k j (m j*n) = ψ k j (m j) * F k j n :=
    eventually_all.mpr fun j => he' j (m j) (hm' j)
  apply negligible_limit hX
  intro ε hε
  filter_upwards [hmain ε hε,scale_positive hX hI h₀ b₀,h₁,he m₀ hm₀,h₂]
    with k hk hp hp' hd₀ hd'
  have hv := clear_sum hD hm₀ hc hd (hw k) (hI k).1 hp hp'
    (ω:=ω k) (ψ:=ψ k) (f:=f k) (F:=F k) hd₀.2 (fun j => (hd' j).2)
  change ‖∑ x ∈ progressionSpan D B (I k), shiftEntry h (f k) (F k) (W k) x‖ ≤ _ at hk
  unfold h W B at hk
  rw [hv,norm_mul,norm_mul,hd₀.1,norm_prod] at hk
  simpa only [fun j => (hd' j).1,prod_const_one,one_mul] using hk

end
end AffineElliott
end
