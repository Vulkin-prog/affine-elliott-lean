module

public import AffineElliott.SampleLoss

/-! # A finite upper bound for the distinguished-site correlation -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {s C Q M N l r : ℕ} {U V ρ τ : ℝ} {A : Finset ℕ} {h : Fin s → ℤ}
    {w f ω : ℕ → ℂ} {F ψ : Fin s → ℕ → ℂ}

/-- The reference expression uses the joint dilation phase but no
side letters. -/
def refSum (A : Finset ℕ) (C Q : ℕ) (U V τ : ℝ) (h : Fin s → ℤ)
    (N l r : ℕ) (w f φ : ℕ → ℂ) :=
  ∑ x ∈ Ioc 0 (sampleWidth C Q * N),
    reference Q τ (queries A U V l r x) (sites h C Q) (coefficient w φ x) (fun i => f (x+i))

theorem retained_bound (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    (hn : ∀ j, h j ≠ 0) (hh : ∀ j, (h j).natAbs ≤ C) (hN : 1 ≤ N)
    (hr : SampleRange h C N l r) (hw : Weight M w) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hF : ∀ j n, ‖F j n‖ ≤ 1) (he : ExactAt A f ω) (he' : ∀ j, ExactAt A (F j) (ψ j))
    (hρ : 0 < ρ) (hu : ρ ≤ 1/4) (hτ : 0 < τ) (hU : 0 < U) (hV : 0 < V) :
    τ * ρ^s * (Q * (retained h A U V l r (shiftEntry h f F w)).re) ≤
      2 * τ^2 * (1+(ρ^s)^2*V) * (Q * sampleMass A C Q N) +
      2*ρ * ((s:ℝ)*(4*C+3)*Q * (sampleMass A C Q N / U)) +
      refSum A C Q U V τ h N l r w f (jointPhase ω ψ) := by
  let T := Ioc 0 (sampleWidth C Q * N)
  let φ := jointPhase ω ψ
  have hv (x i d : ℕ) (hd : d ∈ queries A U V l r x i) :=
    (mem_filter.mp hd).1
  have ht := sum_le_sum (s:=T) (fun x _ => prediction (A:=queries A U V l r x)
    (B:=sites h C Q) (a:=coefficient w φ x) (f:=letters A U V F x)
    (H:=Q) (s:=s) (S:=fun i => f (x+i))
    hρ.le hu hτ.le (letters_bound A U V hF x) (fun i _ => hf _)
    (fun i _ d hd => coefficient_bound hw (jointPhase_norm (he d (hv x i d hd)).1
      (fun j => (he' j d (hv x i d hd)).1)) x i)
    (fun i _ d _ => sites_card h C Q i d)
    (fun i hi d hd e he hne => sites_disjoint hn hh (mem_range.mp hi)
      (hA d (hv x i d hd)).2 (hA e (hv x i e he)).2 hne)
    (fun i _ => query_cap hV.le A U l r x i))
  unfold T φ at ht
  rw [← mul_sum,extract_all hQ hA hh hr he he',sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum] at ht
  exact ht.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (query_mass hN A C Q l r U V) (by positivity))
    (mul_le_mul_of_nonneg_left (letters_mass hN hQ hU A C V hF) (by positivity))) le_rfl)

/-- Deterministic estimate before passage to the limit in the scale. -/
theorem sample_estimate (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    (hn : ∀ j, h j ≠ 0) (hh : ∀ j, (h j).natAbs ≤ C) (hN : 1 ≤ N)
    (hr : SampleRange h C N l r) (hw : Weight M w) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hF : ∀ j n, ‖F j n‖ ≤ 1) (he : ExactAt A f ω) (he' : ∀ j, ExactAt A (F j) (ψ j))
    (hρ : 0 < ρ) (hu : ρ ≤ 1/4) (hτ : 0 < τ) (hU : 0 < U) (hV : 0 < V) :
    τ * ρ^s * Q * #A * (∑ n ∈ Ioc l r, shiftEntry h f F w n).re ≤
      2 * τ^2 * (1+(ρ^s)^2*V) * (Q * sampleMass A C Q N) +
      2*ρ * ((s:ℝ)*(4*C+3)*Q * (sampleMass A C Q N / U)) +
      refSum A C Q U V τ h N l r w f (jointPhase ω ψ) +
      τ * ρ^s * Q * (s+1:ℝ) * lossBudget A C Q N U V := by
  have hb := retained_bound hQ hA hn hh hN hr hw hf hF he he' hρ hu hτ hU hV
  have h₁ := discarded hQ hA hr U V (shift_bound h hf hF hw)
  have h₂ := (Complex.re_le_norm _).trans h₁
  rw [Complex.sub_re,← Complex.ofReal_natCast,Complex.re_ofReal_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ τ*ρ^s*Q by positivity)
  linarith only [hb,h₃]

end
end AffineElliott
end
