module

public import AffineElliott.MalcevTransfer

/-! # Terminal power estimate for varying arbitrary Mal'cev logarithms -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Terminal Chowla.Ladder Chowla.MarkedGraph
open Chowla.Levels (Word)
open ErdosGRH
variable {x z a b B C E γ c : ℝ} {σ : Signal} {j k m : ℕ}

def MalcevRow (x z : ℝ) (σ : Signal) (a b B C : ℝ) (j k m : ℕ) (η : ℝ) : Prop :=
  ∀ P Q r S, Parameters x z P Q r S a b B C →
    average ⟨σ,z,P,Q,r,S,j⟩ (Malcev.Test k m r ((P:ℝ)^η)) ≤ 1/(P:ℝ)^η

theorem malcev_transfer (k m : ℕ) {δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (z : ℝ) (σ : Signal) (b B C : ℝ) (j : ℕ), 0 ≤ z →
      PowerRow x z σ a b B C j (Malcev.step k m) m δ →
        MalcevRow x z σ a b B C j k m η := by
  obtain ⟨A,hA,hT⟩ := Malcev.transfer k m
  have hA' := zero_lt_one.trans_le hA
  let η := δ/A
  have hη : 0 < η := div_pos hδ hA'
  have he : η ≤ δ := div_le_self hδ.le hA
  refine ⟨η,hη,he,?_⟩
  have hlarge := (tendsto_rpow_atTop ha).comp tendsto_log_atTop
  filter_upwards [hlarge.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop hη).comp hlarge).eventually_ge_atTop (exp 1)] with x hx hx'
  intro z σ b B C j hz hw P Q r S hd
  have hp : 1 ≤ (P:ℝ) := hx.trans hd.lowerP
  have hpp := zero_lt_one.trans_le hp
  have ht : exp 1 ≤ (P:ℝ)^η :=
    hx'.trans (rpow_le_rpow (zero_le_one.trans hx) hd.lowerP hη.le)
  have hlog : A*log ((P:ℝ)^η) = log ((P:ℝ)^δ) := by
    rw [log_rpow hpp,log_rpow hpp]
    unfold η
    field_simp
  let D : Scene := ⟨σ,z,P,Q,r,S,j⟩
  have hv : Valid r (Varies (Malcev.step k m) m r (log ((P:ℝ)^δ))) :=
    fun _ _ h => properties (Or.inr h)
  have hi := average_mono (D:=D) (M:=Malcev.Test k m r ((P:ℝ)^η)) hz hv
    (fun u f h => hlog ▸ hT r _ u f ht h)
  exact hi.trans ((hw P Q r S hd).trans
    (one_div_le_one_div_of_le (rpow_pos_of_pos hpp η) (rpow_le_rpow_of_exponent_le hp he)))

theorem finite_malcev (hGRH : DirichletLNonvanishingRightOfHalf)
    (hγ : 0 < γ) (hc : 0 < c) (ha : 0 < a) (hb : 1000000 ≤ b)
    (hB : b ≤ B) (hC : 0 < C) (E : ℝ) (j k m : ℕ) :
    ∃ A η : ℝ, 2 ≤ A ∧ 0 < η ∧ η ≤ 1/A ∧ ∀ᶠ x : ℝ in atTop, ∀ σ : Signal,
      RowPrimes x σ γ → RowTwists x σ A c →
      ∀ z : ℝ, 1 < z → |log z - log x| ≤ E * (R x)^2 →
        MalcevRow x z σ a b B C j k m η := by
  obtain ⟨A,hA,hw⟩ := finite_power hGRH hγ hc ha hb hB hC E j (Malcev.step k m) m
  obtain ⟨η,hη,he,ht⟩ := malcev_transfer k m ha (show 0 < 1/A from one_div_pos.mpr (by linarith))
  refine ⟨A,η,hA,hη,he,?_⟩
  filter_upwards [hw,ht] with x hi hi'
  intro σ hp htw z hz hz'
  exact hi' z σ b B C j (zero_le_one.trans hz.le) (hi σ hp htw z hz hz')

theorem uniform_malcev (hGRH : DirichletLNonvanishingRightOfHalf)
    (hγ : 0 < γ) (hc : 0 < c) (ha : 0 < a) (hb : 1000000 ≤ b)
    (hB : b ≤ B) (hC : 0 < C) (E : ℝ) (j k m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (X Z : ℕ → ℝ) (σ : ℕ → Signal), Tendsto X atTop atTop →
      PrimeAction X σ γ → TwistSavings X σ c → Near X Z E →
      ∀ᶠ i in atTop, MalcevRow (X i) (Z i) (σ i) a b B C j k m η := by
  obtain ⟨A,η,hA,hη,_,hw⟩ := finite_malcev hGRH hγ (half_pos hc) ha hb hB hC E j k m
  refine ⟨η,hη,?_⟩
  intro X Z σ hx hp ht hn
  filter_upwards [hx.eventually hw,hp,rows_of_twistSavings hx hc ht (by linarith : 1 ≤ A),hn]
    with i hi hp' ht' hz
  exact hi (σ i) hp' ht' (Z i) hz.1 hz.2

theorem terminal_malcev (hGRH : DirichletLNonvanishingRightOfHalf)
    {X Z : ℕ → ℝ} {σ : ℕ → Signal} (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C) (j k m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, MalcevRow (X i) (Z i) (σ i) a b B C j k m η := by
  obtain ⟨hx,⟨γ,hγ,hp⟩,c,hc,ht⟩ := hs
  obtain ⟨η,hη,hw⟩ := uniform_malcev hGRH hγ hc ha hb hB hC E j k m
  exact ⟨η,hη,hw X Z σ hx hp ht hn⟩

end LastBlock

end
end AffineElliott
end
