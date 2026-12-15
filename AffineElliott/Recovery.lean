module

public import AffineElliott.ExteriorMeans
public import Chowla.Law.Band

/-! # A one-word dictionary for every scale in Lemma 11.2 -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LimitLaw
open MeasureTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {T : Slice Ω} {A B : Set ℚ} {U V : Set Ω} {q : ℚ} {k : ℕ}
  {j : Fin k → ℚ} {c : Fin k → Bool} {f : Ω → ℂ}
open ErdosGRH
open Chowla (Signal)
variable {X : ℕ → ℝ} {s : ℕ → Signal} {d : ℕ → ℕ → ℂ}

variable {Y : Type*} [MeasurableSpace Y] {P : ℕ}

def Slides (S : Y → Y) (P : ℕ) (C : Y → ℂ) (D : Finset (Fin P → ℂ)) :=
  Measurable C ∧ (∀ y, ‖C y‖ ≤ 1) ∧ ∀ y, (fun v : Fin P => C (S^[v.val] y)) ∈ D

def error (μ : Measure Ω) (D : ℕ → Ω → Y) (φ : ℕ → ℂ)
    (M : Ω → ℂ) (P : ℕ) (C : Y → ℂ) :=
  (∑ p ∈ Chowla.Law.primes P, ∫ y, ‖C (D p y) - φ p * M y‖^2 ∂μ) / (Chowla.Law.primes P).card

def Recover (μ : Measure Ω) (S : Y → Y) (D : ℕ → Ω → Y) (φ : ℕ → ℂ) (M : Ω → ℂ) :=
  ∃ (C : ℕ → Y → ℂ) (B : ∀ P, Finset (Fin P → ℂ)),
    (∀ P, Slides S P (C P) (B P)) ∧
    (∀ P, (B P).card = 1 ∧ error μ D φ M P (C P) = 0) ∧
    (fun P => log (B P).card) =o[atTop] (fun P => ((Chowla.Law.primes P).card:ℝ)) ∧
    Tendsto (fun P => error μ D φ M P (C P)) atTop (𝓝 0)

theorem zero_recovery (S : Y → Y) (D : ℕ → Ω → Y) (φ : ℕ → ℂ)
    {M : Ω → ℂ} (h : M =ᵐ[μ] 0) : Recover μ S D φ M := by
  have he (P : ℕ) : error μ D φ M P (fun _ => 0) = 0 := by
    unfold error
    rw [sum_eq_zero,zero_div]
    intro p _
    apply integral_eq_zero_of_ae
    filter_upwards [h] with y hy
    simp [hy]
  refine ⟨fun _ _ => 0,fun _ => {0},?_,fun P => ⟨card_singleton _,he P⟩,?_,?_⟩
  · intro P
    exact ⟨measurable_const,by simp,fun _ => mem_singleton.mpr rfl⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards with P
    simp [mul_nonneg hε.le]
  · simp_rw [he]
    exact tendsto_const_nhds

/-- The input space is any compact slice, in particular (1,5].
The observation lives on the full target space with its shifts and
prime dilations. The same observation works for every prime and P. -/
theorem recovery [IsFiniteMeasure μ] (hGRH : DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X s) (hd : ∀ i n, 0 < n → ‖d i n‖ = 1)
    (h : IsLimit μ T X s d) (S : Y → Y) (D : ℕ → Ω → Y) (φ : ℕ → ℂ) :
    Recover μ S D φ (μ[T.letter 0 | field T {0}ᶜ]) := by
  exact zero_recovery S D φ ((exterior_means hGRH hs hd h).1 0)

omit [MeasurableSpace Y] in
/-- Check the interval and both endpoints independently of name resolution. -/
theorem recovery_band (μ : Measure Ω) (D : ℕ → Ω → Y) (φ : ℕ → ℂ)
    (M : Ω → ℂ) (P : ℕ) (C : Y → ℂ) :
    error μ D φ M P C =
      (∑ p ∈ (Ico P (2*P)).filter Nat.Prime, ∫ y, ‖C (D p y) - φ p * M y‖^2 ∂μ) /
        ((Ico P (2*P)).filter Nat.Prime).card := rfl

end LimitLaw

end
end AffineElliott
end
