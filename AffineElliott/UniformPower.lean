module

public import AffineElliott.TerminalPower
public import AffineElliott.FiniteTerminal

/-! # One exponent for all rows of the terminal power theorem -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla (Signal)
open Chowla.Ladder (R)
open ErdosGRH
variable {x z A D E a b B C γ c : ℝ} {σ : Signal}

/-- All terminal parameters and all geometries use the same exponent. -/
def PowerRow (x z : ℝ) (σ : Signal) (a b B C : ℝ) (j s m : ℕ) (δ : ℝ) : Prop :=
  ∀ P Q h S, Parameters x z P Q h S a b B C →
    maximal ⟨σ,z,P,Q,h,S,j⟩ s m (log ((P:ℝ)^δ)) ≤ 1/(P:ℝ)^δ

theorem PowerRow.mono {j s m : ℕ} {δ ε : ℝ}
    (w : PowerRow x z σ a b B C j s m δ)
    (hz : 0 ≤ z) (hx : exp 1 ≤ (log x)^a) (he : ε ≤ δ) :
    PowerRow x z σ a b B C j s m ε := by
  intro P Q h S d
  have hP := (one_le_exp_iff.mpr zero_le_one).trans (hx.trans d.lowerP)
  have hp := rpow_le_rpow_of_exponent_le hP he
  have h' := rpow_pos_of_pos (zero_lt_one.trans_le hP) ε
  exact (maximal_mono (D:=⟨σ,z,P,Q,h,S,j⟩) hz (log_le_log h' hp) s m).trans
    ((w P Q h S d).trans (one_div_le_one_div_of_le h' hp))

/-- Fix the prime and twist exponents. One cutoff, chosen before the row,
controls every admissible scale. Its reciprocal is a valid saving exponent.
The theorem does not give a numerical value for this cutoff. -/
theorem finite_power (hGRH : DirichletLNonvanishingRightOfHalf)
    (hγ : 0 < γ) (hc : 0 < c) (ha : 0 < a) (hb : 1000000 ≤ b)
    (hB : b ≤ B) (hC : 0 < C) (E : ℝ) (j s m : ℕ) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ᶠ x : ℝ in atTop, ∀ σ : Signal,
      RowPrimes x σ γ → RowTwists x σ A c →
      ∀ z : ℝ, 1 < z → |log z - log x| ≤ E * (R x)^2 →
      PowerRow x z σ a b B C j s m (1/A) := by
  apply finite_family hγ hc E (fun x z σ => PowerRow x z σ a b B C j s m)
  · filter_upwards [((tendsto_rpow_atTop ha).comp tendsto_log_atTop).eventually_ge_atTop
      (exp 1)] with x hx
    exact fun z σ hz _ _ he hi => PowerRow.mono hi (zero_le_one.trans hz.le) hx he
  · intro X Z σ hs hn
    exact terminal_power hGRH hs hn ha hb hB hC j s m

/-- The exponent works for every sequence with the stated exponents. The
starting index may depend on the sequence and its implied constants. -/
theorem uniform_power (hGRH : DirichletLNonvanishingRightOfHalf)
    (hγ : 0 < γ) (hc : 0 < c) (ha : 0 < a) (hb : 1000000 ≤ b)
    (hB : b ≤ B) (hC : 0 < C) (E : ℝ) (j s m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ (X Z : ℕ → ℝ) (σ : ℕ → Signal), Tendsto X atTop atTop →
      PrimeAction X σ γ → TwistSavings X σ c → Near X Z E →
      ∀ᶠ i in atTop, PowerRow (X i) (Z i) (σ i) a b B C j s m δ := by
  obtain ⟨A,hA,hw⟩ := finite_power hGRH hγ (half_pos hc) ha hb hB hC E j s m
  refine ⟨1/A, one_div_pos.mpr (by linarith),
    one_div_le_one_div_of_le (by norm_num) hA, ?_⟩
  intro X Z σ hx hp ht hn
  filter_upwards [hx.eventually hw, hp, rows_of_twistSavings hx hc ht (by linarith : 1 ≤ A),
    hn] with i hi hp' ht' hz
  exact hi (σ i) hp' ht' (Z i) hz.1 hz.2

end LastBlock

end
end AffineElliott
end
