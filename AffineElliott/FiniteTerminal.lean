module

public import AffineElliott.Stretched

/-! # One finite twist test suffices for the stretched estimate -/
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

/-- The prime identities for one row, up to the specified threshold. -/
def RowPrimes (x : ℝ) (σ : Signal) (γ : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℝ) ≤ exp ((log x)^γ) →
    ∀ n : ℕ, 0 < n → σ.value (p*n) = σ.phase p * σ.value n

/-- One logarithmic saving, with a single range parameter for all three tests. -/
def RowTwists (x : ℝ) (σ : Signal) (A c : ℝ) : Prop :=
  ∀ q : ℕ, [NeZero q] → (q:ℝ) ≤ (log x)^A →
  ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ x^A →
  ∀ y : ℝ, 0 < y → |log y - log x| ≤ A * (R x)^2 →
  ‖∑ n ∈ Ioc 0 ⌊y⌋₊, σ.value n * χ n * (n:ℂ)^((t:ℂ)*Complex.I)‖ ≤ y / (log x)^c

theorem RowTwists.mono (h : RowTwists x σ A c) (hx : 1 ≤ x)
    (hl : 1 ≤ log x) (hd : D ≤ A) : RowTwists x σ D c := by
  intro q _ hq χ t ht y hy hn
  exact h q (hq.trans (rpow_le_rpow_of_exponent_le hl hd)) χ t
    (ht.trans (rpow_le_rpow_of_exponent_le hx hd)) y hy
    (hn.trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _)))

/-- All terminal parameters and all geometries use the same exponent. -/
def RowEstimate (x z : ℝ) (σ : Signal) (a b B C : ℝ) (j s m : ℕ) (δ : ℝ) : Prop :=
  ∀ P Q h S, Parameters x z P Q h S a b B C →
    maximal ⟨σ,z,P,Q,h,S,j⟩ s m ((log P)^δ) ≤ 1/exp ((log P)^δ)

theorem RowEstimate.mono {j s m : ℕ} {δ ε : ℝ}
    (w : RowEstimate x z σ a b B C j s m δ)
    (hz : 0 ≤ z) (hx : exp 1 ≤ (log x)^a) (he : ε ≤ δ) :
    RowEstimate x z σ a b B C j s m ε := by
  intro P Q h S d
  have hP : 1 ≤ log P := by
    simpa only [log_exp] using log_le_log (exp_pos 1) (hx.trans d.lowerP)
  have hp := rpow_le_rpow_of_exponent_le hP he
  exact (maximal_mono (D:=⟨σ,z,P,Q,h,S,j⟩) hz hp s m).trans
    ((w P Q h S d).trans (one_div_le_one_div_of_le (exp_pos _) (exp_le_exp.mpr hp)))


/-- Turn an asymptotic result for all controlled sequences into a single
twist test, uniform over rows, scales and the auxiliary data in F. -/
theorem finite_family (hγ : 0 < γ) (hc : 0 < c) (E : ℝ)
    (F : ℝ → ℝ → Signal → ℝ → Prop)
    (hmono : ∀ᶠ x : ℝ in atTop, ∀ (z : ℝ) (σ : Signal), 1 < z →
      ∀ {δ ε : ℝ}, ε ≤ δ → F x z σ δ → F x z σ ε)
    (hall : ∀ {X Z : ℕ → ℝ} {σ : ℕ → Signal}, ArrayControl X σ → Near X Z E →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, F (X i) (Z i) (σ i) δ) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ᶠ x : ℝ in atTop, ∀ σ : Signal,
      RowPrimes x σ γ → RowTwists x σ A c →
      ∀ z : ℝ, 1 < z → |log z - log x| ≤ E * (R x)^2 →
      F x z σ (1/A) := by
  let K (i : ℕ) : ℝ := (i:ℝ) + 2
  have hk : Tendsto K atTop atTop := tendsto_atTop_mono
    (fun i => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)) tendsto_natCast_atTop_atTop
  by_contra! fail
  have bad (i : ℕ) : ∃ (x : ℝ) (σ : Signal) (z : ℝ),
      K i ≤ x ∧ RowPrimes x σ γ ∧ RowTwists x σ (K i) c ∧
      1 < z ∧ |log z - log x| ≤ E * (R x)^2 ∧
      ¬ F x z σ (1/K i) := by
    obtain ⟨x,⟨σ,hp,ht,z,hz,hn,hw⟩,hx⟩ := ((fail (K i) (by dsimp [K]; simp)).and_eventually
      (eventually_ge_atTop (K i))).exists
    exact ⟨x,σ,z,hx,hp,ht,hz,hn,hw⟩
  choose X σ Z rows using bad
  have hx : Tendsto X atTop atTop := tendsto_atTop_mono (fun i => (rows i).1) hk
  have hn : Near X Z E :=
    Eventually.of_forall fun i => ⟨(rows i).2.2.2.1, (rows i).2.2.2.2.1⟩
  have hs : ArrayControl X σ := by
    refine ⟨hx, ⟨γ,hγ,Eventually.of_forall fun i => (rows i).2.1⟩, c,hc,?_⟩
    intro A _
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [hx.eventually_ge_atTop 1, (tendsto_log_atTop.comp hx).eventually_ge_atTop 1,
      hk.eventually_ge_atTop A] with i h₁ h₂ h₃
    intro q _ hq χ t ht y hy hr
    rw [one_mul]
    exact ((rows i).2.2.1.mono h₁ h₂ h₃) q hq χ t ht y hy hr
  obtain ⟨δ,hδ,hw⟩ := hall hs hn
  have he : Tendsto (fun i => 1 / K i) atTop (𝓝 0) := by
    simpa only [one_div, Pi.inv_def] using hk.inv_tendsto_atTop
  obtain ⟨i,hi,hmono',he'⟩ := (hw.and ((hx.eventually hmono).and
    (he.eventually (ge_mem_nhds hδ)))).exists
  exact (rows i).2.2.2.2.2 (hmono' (Z i) (σ i) (rows i).2.2.2.1 he' hi)

/-- Fix the prime and twist exponents. One cutoff, chosen before the row,
controls every admissible scale. Its reciprocal is a valid saving exponent.
The theorem does not give a numerical value for this cutoff. -/
theorem finite_terminal (hGRH : DirichletLNonvanishingRightOfHalf)
    (hγ : 0 < γ) (hc : 0 < c) (ha : 0 < a) (hb : 1000000 ≤ b)
    (hB : b ≤ B) (hC : 0 < C) (E : ℝ) (j s m : ℕ) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ᶠ x : ℝ in atTop, ∀ σ : Signal,
      RowPrimes x σ γ → RowTwists x σ A c →
      ∀ z : ℝ, 1 < z → |log z - log x| ≤ E * (R x)^2 →
      RowEstimate x z σ a b B C j s m (1/A) := by
  apply finite_family hγ hc E (fun x z σ => RowEstimate x z σ a b B C j s m)
  · filter_upwards [((tendsto_rpow_atTop ha).comp tendsto_log_atTop).eventually_ge_atTop
      (exp 1)] with x hx
    exact fun z σ hz _ _ he hi => RowEstimate.mono hi (zero_le_one.trans hz.le) hx he
  · intro X Z σ hs hn
    obtain ⟨δ,hδ,_,hw⟩ := terminal_stretched hGRH hs hn ha hb hB hC j s m
    exact ⟨δ,hδ,hw⟩

/-- The unspecified constant in the asymptotic hypothesis is absorbed at
one fixed range. No control on its growth as a function of the range is needed. -/
theorem rows_of_twistSavings {X : ℕ → ℝ} {σ : ℕ → Signal}
    (hx : Tendsto X atTop atTop) (hc : 0 < c) (ht : TwistSavings X σ c)
    (hA : 1 ≤ A) : ∀ᶠ i in atTop, RowTwists (X i) (σ i) A (c/2) := by
  obtain ⟨K,_,hw⟩ := ht A hA
  have hk := (tendsto_rpow_atTop (half_pos hc)).comp (tendsto_log_atTop.comp hx)
  filter_upwards [hw, hk.eventually_ge_atTop K, hx.eventually_gt_atTop 1] with i hi hK hi'
  intro q _ hq χ t ht' y hy hr
  refine (hi q hq χ t ht' y hy hr).trans ?_
  have hl := log_pos hi'
  have h₂ := rpow_pos_of_pos hl (c/2)
  calc
    _ ≤ (log (X i))^(c/2) * y / (log (X i))^c := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK hy.le)
        (rpow_pos_of_pos hl _).le
    _ = y / (log (X i))^(c/2) := by
      rw [show (log (X i))^c = (log (X i))^(c/2) * (log (X i))^(c/2) from
        by rw [← rpow_add hl, add_halves]]
      field_simp

/-- The exponent works for every sequence with the stated exponents. The
starting index may depend on the sequence and its implied constants. -/
theorem uniform_terminal (hGRH : DirichletLNonvanishingRightOfHalf)
    (hγ : 0 < γ) (hc : 0 < c) (ha : 0 < a) (hb : 1000000 ≤ b)
    (hB : b ≤ B) (hC : 0 < C) (E : ℝ) (j s m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ (X Z : ℕ → ℝ) (σ : ℕ → Signal), Tendsto X atTop atTop →
      PrimeAction X σ γ → TwistSavings X σ c → Near X Z E →
      ∀ᶠ i in atTop, RowEstimate (X i) (Z i) (σ i) a b B C j s m δ := by
  obtain ⟨A,hA,hw⟩ := finite_terminal hGRH hγ (half_pos hc) ha hb hB hC E j s m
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
