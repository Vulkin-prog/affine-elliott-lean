module

public import AffineElliott.BlockTransfer
public import Chowla.Ladder.Native

/-! # Section 10 for genuine inverse-theorem witnesses -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla (Signal)
open Chowla.Ladder (Spot arrays LocalDecay)
open Chowla.Wave (Source)

/-- For each fixed inverse threshold one class of witnesses works for
every block length. Along any sequence satisfying the two analytic
hypotheses of Proposition 2.1, the maximal local mean tends to zero on
all comparable dyadic ranges for all growing admissible lengths. -/
theorem native_blocks (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (j : ℕ) (hj : 1 ≤ j) (δ : ℝ) (hd : 0 < δ) :
    ∃ (A : Source) (κ : ℝ), 0 < κ ∧
    (∀ M : ℕ, 0 < M → Chowla.Sieve.InverseOn (j+1) M δ κ (fun u => u ∈ A.tests)) ∧
    Chowla.Direct.SourceBounds j A ∧ Chowla.Wave.SmallApprox A.system ∧
    ∀ {X : ℕ → ℝ} {s : ℕ → Signal} {Z H : ℕ → ℕ}, ArrayControl X s →
    ∀ C : ℝ, 1 ≤ C → (∀ᶠ i in atTop, X i / C ≤ Z i ∧ (Z i:ℝ) ≤ C * X i) →
    Tendsto H atTop atTop → (∀ᶠ i in atTop, H i ≤ Z i) →
      Tendsto (fun i => BlockMean (s i) A.system (Z i) (H i)) atTop (𝓝 0) := by
  obtain ⟨A,κ,hκ,hi,ha,hb,he⟩ := Chowla.Ladder.native_source hGRH j hj δ hd
  refine ⟨A,κ,hκ,hi,ha,hb,?_⟩
  intro X s Z H h C hC hz hh hle
  have ht := arrays_comparable (Y := fun i => Z i) (tendsto_arrays h) hC hz
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨D,hD⟩ := he (ε/2) (by positivity)
  filter_upwards [ht.eventually hD,hh.eventually_ge_atTop D,hle] with i h₁ h₂ h₃
  have h₀ : 0 ≤ BlockMean (s i) A.system (Z i) (H i) :=
    @Chowla.Ladder.mean_nonneg (s i) A.system _ _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg h₀]
  exact (h₁ _ _ rfl h₂ h₃).trans_lt (by linarith)

end
end AffineElliott
end
