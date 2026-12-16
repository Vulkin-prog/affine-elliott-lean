module

public import AffineElliott.PlainEnergy

/-! # Dense symmetric overlaps without arithmetic replacement -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla
open Chowla.Levels.Band
open Chowla.MarkedGraph
set_option linter.concreteInstances false
variable [σ₀ : Signal]
variable {P U : Finset ℕ} {Q η R : ℝ} {X h j M : ℕ} {A : ℕ → ℂ}

variable {ι : Type*} [Fintype ι] {z : ι → ℕ} {f : ι → ℕ → ℂ}

/-- No assumption on the nature or complexity of the tests, beyond
support and the pointwise unit ball. In particular they need not be nilsequences. -/
theorem plain_graph (act : Acts U) (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hη : 0 < η) (hR : 0 < R)
    (hm : ∑ n ∈ Ico 1 (length X Q), (ν P j n)^2 ≤ (length X Q:ℝ)*R^2)
    (hb : η*R*X ≤ ∑ i, ‖score P U j h (z i) (f i)‖)
    (hn : 4 ≤ η^2 * U.card) :
    ∃ E, Graph E z f U X h Q (η^2/4) := by
  have : Nonempty ι := by
    by_contra! h
    have ht := a.xpos
    have h₁ : 0 < η*R*X := by positivity
    simpa using (not_le_of_gt h₁) (by simpa using hb)
  obtain ⟨c,hc,he⟩ := b.aligned (P:=P) (U:=U) (j:=j) a hf
  have hs (n : ℕ) (h' : 3*X ≤ n) : bundle c f n = 0 := by
    by_contra hz
    exact (b.global a hf c hz).2.not_ge h'
  have h₁ := plain_energy act a g hs hη hR hm (hb.trans_eq he.symm)
  have hzero : Discrepancy P U 0 (length X Q) (step h Q) f 0 := by
    simp [Discrepancy,fluctuation]
  have h₂ := b.erase a g hf hzero c hc
  simp only [zero_mul, zero_add] at h₂
  refine ⟨_, graph_of_overlap a b g hf hu hn ?_⟩
  have hQ := a.qpos
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have h₄ := (eq_div_iff hQ.ne').mp a.y_width
  apply le_of_mul_le_mul_left _ hQ
  linarith only [h₃,show 0 ≤ η^2*(X:ℝ)*(U.card:ℝ)^2 by positivity,
    congrArg (fun x : ℝ => x * η^2 * (U.card:ℝ)^2) h₄]

end LastBlock

end
end AffineElliott
end
