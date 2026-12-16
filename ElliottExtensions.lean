module

public import AffineElliott.BiasExample
public import AffineElliott.UniformConductor
public import AffineElliott.TerminalMargin
public import AffineElliott.RepeatedShift
public import AffineElliott.RealTerminal
public import AffineElliott.LocalMalcev
public import AffineElliott.MarkedMalcev
public import AffineElliott.FiniteArrayInverse
public import AffineElliott.RobustArray
public import AffineElliott.MovingCriterion
public import AffineElliott.FrequencyBudget
public import AffineElliott.MarkedIntervals
public import AffineElliott.Inverse
public import AffineGRH.New.Main

/-! # Unconditional forms of the additional criteria and terminal estimates -/

open Finset Real Filter
open scoped Classical Topology ComplexConjugate
namespace AffineElliott
public section

variable {k M q : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {δ : ℝ} {f : ℕ → ℂ}

theorem interval_inverse_unconditional (ha : Forms a b) (hM : 0 < M) {α : ℝ}
    (hα : 0 < α) (hu : α ≤ 1)
    {C : ℝ} (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ I : Finset ℕ, Set.OrdConnected (I : Set ℕ) →
        (∀ n ∈ I, 0 < n ∧ (n:ℝ) ≤ C*X) →
      ∀ f B : Fin k → ℕ → ℂ, (∀ j, MultiplicativeDisk (f j)) →
        (∀ j n, 0<n → ‖B j n‖ ≤ 1) → ∀ w : ℕ → ℂ, Weight M w →
      ∀ y : Fin k → ℝ, (∀ j, exp ((log X)^α) ≤ y j ∧ y j ≤ X) →
      δ * X ≤ ‖markedSum a b f B y w I‖ →
      Simultaneous (beta a b) f y X K :=
  interval_inverse hα hu (inverse_at New.grh ha hM (half_pos hα) (by linarith)) hC hδ

open Frequency in
theorem Frequency.inverse_tracks_unconditional
    (ha : Forms a b) (hM : 0 < M) {α : ℝ} (hα : 0 < α) (hu : α ≤ 1) :
    TrackedInverse a b M α :=
  Frequency.inverse_tracks hα (inverse_at New.grh ha hM hα hu)

open Frequency in
theorem Frequency.criterion_unconditional {ι : Type*} {l : Filter ι} {A X Z : ι → ℝ}
    {H : ∀ q : ℕ, DirichletCharacter ℂ q → Prop}
    (ha : Forms a b) (hM : 0 < M)
    (hh : ∀ q, ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → H q χ)
    (hx : Tendsto X l atTop) (hz : Tendsto Z l atTop) :
    Uniform l a b M H X A Z ↔ Tendsto (fun i => A i - penalty (X i) (Z i)) l atTop :=
  Frequency.criterion ha (inverse_at New.grh ha hM one_pos le_rfl) hh hx hz

open Frequency in
theorem Frequency.prefix_tracks_unconditional (ha : Forms a b) (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ), (∀ j, MultiplicativeDisk (f j)) →
        Weight M w → η*X < ‖partialSum (entry a b f w) ⌊X⌋₊‖ →
        ∀ j, ∃ t : ℝ, |t| ≤ K * X^(k-1) ∧ Tracks (f j) X K t :=
  Frequency.prefix_tracks ha (inverse_at New.grh ha hM one_pos le_rfl) hη

open Frequency in
theorem Frequency.adaptive_unconditional (ha : Forms a b) (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ),
      (∀ j, MultiplicativeDisk (f j)) → Weight M w →
      (∃ j, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ C → ∀ χ : DirichletCharacter ℂ q,
        χ.IsPrimitive → ∀ t : ℝ, |t| ≤ C*X^(k-1) →
          ∃ Z : ℝ, C + penalty X Z < distSq (f j) (twist χ t) Z) →
        ‖partialSum (entry a b f w) ⌊X⌋₊‖ ≤ η*X :=
  Frequency.adaptive ha (inverse_at New.grh ha hM one_pos le_rfl) hη

open Frequency in
theorem Frequency.uniform_varying_unconditional (ha : Forms a b) (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ᶠ X : ℝ in atTop, ∀ A : ℝ, A₀ ≤ A →
      ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ),
      (∀ j, MultiplicativeDisk (f j)) → Weight M w →
      (∃ j, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ A → ∀ χ : DirichletCharacter ℂ q,
        χ.IsPrimitive → ∀ t : ℝ,
        |t| ≤ A*X^(k-1) → A ≤ distSq (f j) (twist χ t) (A*X^(k-1))) →
      ‖partialSum (entry a b f w) ⌊X⌋₊‖ ≤ η*X :=
  Frequency.uniform_varying ha (inverse_at New.grh ha hM one_pos le_rfl) hη

theorem uniform_block_rigidity_unconditional
    (ha : Forms a b) (hM : 0 < M) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ Q : ℕ, 0 < Q → ∀ (w : ℕ → ℂ) (F : Fin k → ℕ → ℂ),
      Weight M w → (∀ i, StableAt Q (F i)) → δ ≤ ‖finiteMean a b M Q w F‖ →
      ∀ j, ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        ∀ s : ℝ, ThinDistance (F j) (twist χ s) →
          (q:ℝ) ≤ K ∧ ∀ Y : ℝ, distSq (F j) (twist χ s) Y ≤ K :=
  uniform_block_rigidity New.grh ha hM hδ

theorem uniform_conductor_unconditional
    (ha : Forms a b) (hM : 0 < M) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ Q : ℕ, 0 < Q → ∀ (w : ℕ → ℂ) (F : Fin k → ℕ → ℂ),
      Weight M w → (∀ i, BasedOn Q (F i)) → δ ≤ ‖finiteMean a b M Q w F‖ →
      ∀ j, ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        CharacterAway Q χ (F j) → (q:ℝ) ≤ K ∧ ∀ Y : ℝ, distSq (F j) (twist χ 0) Y ≤ K :=
  uniform_conductor New.grh ha hM hδ

theorem rigid_distance_unconditional
    (hf : MultiplicativeDisk f) (hq : 0 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {s : ℝ} (hthin : ThinDistance f (twist χ s))
    {K : ℝ} {D : ℕ}
    (h : ∃ᶠ X : ℝ in atTop, ∃ t : ℝ, |t| ≤ X^D ∧ Close f X K t) :
    (q:ℝ) ≤ K ∧ ∀ Y : ℝ, distSq f (twist χ s) Y ≤ K :=
  rigid_distance New.grh hf hq hχ hthin h

theorem strong_iff_unbounded_unconditional
    (hf : MultiplicativeDisk f) (hq : 0 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {s : ℝ} (hthin : ThinDistance f (twist χ s)) :
    Strong f ↔ ∀ B : ℝ, ∃ Y : ℝ, B < distSq f (twist χ s) Y :=
  strong_iff_unbounded New.grh hf hq hχ hthin

variable {χ : DirichletCharacter ℂ q} {s : ℝ}

theorem strong_iff_of_bias_unconditional
    (hf : MultiplicativeDisk f) (hq : 0 < q) (hχ : χ.IsPrimitive)
    (hb : PersistentBias f (twist χ s)) :
    Strong f ↔ ∀ B : ℝ, ∃ Y : ℝ, B < distSq f (twist χ s) Y :=
  strong_iff_of_bias New.grh hf hq hχ hb

theorem prime_bias_criterion_unconditional
    {g : ℕ → ℂ} (hg : MultiplicativeDisk g)
    {m : ℕ} (hm : 0 < m) (ξ : DirichletCharacter ℂ m) (hξ : ξ.IsPrimitive) (u : ℝ)
    (h : ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℝ in atTop,
      η * √(log (log X)) ≤ ‖∑ p ∈ primes X, g p * conj (twist ξ u p) / p‖) :
    Strong g ↔ Tendsto (fun X : ℝ => distSq g (twist ξ u) X) atTop atTop :=
  prime_bias_criterion New.grh hg hm ξ hξ u h

theorem Bias.Example.strong_unconditional : Strong Bias.Example.signal :=
  Bias.Example.strong New.grh

section
open Chowla Chowla.Ladder Chowla.Terminal LastBlock
variable {X Z : ℕ → ℝ} {σ : ℕ → Signal} {E α β B C : ℝ}

theorem LastBlock.terminal_budget_unconditional
    (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < α) (hb : 1000000 ≤ β) (hB : β ≤ B) (hC : 0 < C)
    (j s m d : ℕ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S α β B C →
      ∀ H : ℕ, H ≤ height (X i) → 0 < H → 0 < log (H:ℝ) → 0 < R H →
      1 ≤ triple H → ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      ∀ J : ℕ, (J:ℝ) ≤ (log (R (X i)))^d →
      let δ := threshold c H
      exp (√(z δ)) * maximal ⟨σ i,Z i,P,Q,h,S,j⟩ s m ((log P)^η)
        ≤ ε * δ^(2*J) :=
  terminal_budget New.grh hs hn ha hb hB hC j s m d
end

theorem repeated_shift_unconditional (A : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      (∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q, (χ.conductor:ℝ) ≤ A →
        ∀ t : ℝ, |t| ≤ A*N → A < distSq liou (twist χ t) N) ∧
      ∀ h : ℕ, (∑ n ∈ Icc 1 N, liou (n+h) * liou (n+h)) / (N:ℂ) = 1 :=
  repeated_shift New.grh A

section
open Chowla Chowla.Ladder LastBlock
variable {γ c a b B C : ℝ}

theorem LastBlock.finite_terminal_unconditional
    (hγ : 0 < γ) (hc : 0 < c) (ha : 0 < a) (hb : 1000000 ≤ b)
    (hB : b ≤ B) (hC : 0 < C) (E : ℝ) (j s m : ℕ) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ᶠ x : ℝ in atTop, ∀ σ : Signal,
      RowPrimes x σ γ → RowTwists x σ A c →
      ∀ z : ℝ, 1 < z → |log z - log x| ≤ E * (R x)^2 →
      RowEstimate x z σ a b B C j s m (1/A) :=
  finite_terminal New.grh hγ hc ha hb hB hC E j s m

theorem LastBlock.uniform_terminal_unconditional
    (hγ : 0 < γ) (hc : 0 < c) (ha : 0 < a) (hb : 1000000 ≤ b)
    (hB : b ≤ B) (hC : 0 < C) (E : ℝ) (j s m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ (X Z : ℕ → ℝ) (σ : ℕ → Signal), Tendsto X atTop atTop →
      PrimeAction X σ γ → TwistSavings X σ c → Near X Z E →
      ∀ᶠ i in atTop, RowEstimate (X i) (Z i) (σ i) a b B C j s m δ :=
  uniform_terminal New.grh hγ hc ha hb hB hC E j s m

theorem LastBlock.finite_power_unconditional
    (hγ : 0 < γ) (hc : 0 < c) (ha : 0 < a) (hb : 1000000 ≤ b)
    (hB : b ≤ B) (hC : 0 < C) (E : ℝ) (j s m : ℕ) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ᶠ x : ℝ in atTop, ∀ σ : Signal,
      RowPrimes x σ γ → RowTwists x σ A c →
      ∀ z : ℝ, 1 < z → |log z - log x| ≤ E * (R x)^2 →
      PowerRow x z σ a b B C j s m (1/A) :=
  finite_power New.grh hγ hc ha hb hB hC E j s m

theorem LastBlock.uniform_power_unconditional
    (hγ : 0 < γ) (hc : 0 < c) (ha : 0 < a) (hb : 1000000 ≤ b)
    (hB : b ≤ B) (hC : 0 < C) (E : ℝ) (j s m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ (X Z : ℕ → ℝ) (σ : ℕ → Signal), Tendsto X atTop atTop →
      PrimeAction X σ γ → TwistSavings X σ c → Near X Z E →
      ∀ᶠ i in atTop, PowerRow (X i) (Z i) (σ i) a b B C j s m δ :=
  uniform_power New.grh hγ hc ha hb hB hC E j s m

theorem LastBlock.terminal_power_unconditional
    {X Z : ℕ → ℝ} {σ : ℕ → Signal} {E : ℝ}
    (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
      maximal ⟨σ i,Z i,P,Q,h,S,j⟩ s m (log ((P:ℝ)^η)) ≤ 1/(P:ℝ)^η :=
  terminal_power New.grh hs hn ha hb hB hC j s m
end

section
open Chowla
variable {s a₀ M : ℕ} {a : Fin s → ℕ} {b₀ : ℤ} {b : Fin s → ℤ} {δ : ℝ}

theorem finite_array_inverse_unconditional
    (h₀ : 0 < a₀) (ha : ∀ j, 0 < a j) (hsep : ∀ j, (a₀:ℤ)*b j ≠ a j*b₀)
    (hM : 0 < M) (hδ : 0 < δ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ᶠ x : ℝ in atTop, ∀ (σ : Signal) (F : Fin s → Signal)
      (w : ℕ → ℂ) (I : Finset ℕ), InScale x I → Weight M w →
      ActsTo σ ((log x)^A) → (∀ j, ActsTo (F j) A) →
      δ*x ≤ ‖anchoredSum a₀ b₀ a b σ.value (fun j => (F j).value) w I‖ →
      LargeTwistAt x σ A :=
  finite_array_inverse New.grh h₀ ha hsep hM hδ
end

section
open Chowla Chowla.Terminal
variable {s a₀ M : ℕ} {a : Fin s → ℕ} {b₀ : ℤ} {b : Fin s → ℤ} {δ : ℝ}

theorem robust_array_inverse_unconditional
    (h₀ : 0 < a₀) (ha : ∀ j, 0 < a j) (hsep : ∀ j, (a₀:ℤ)*b j ≠ a j*b₀)
    (hM : 0 < M) (hδ : 0 < δ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ᶠ x : ℝ in atTop, ∀ (σ : Signal) (F : Fin s → Signal) (w : ℕ → ℂ) (I : Finset ℕ),
      InScale x I → Weight M w →
      DilationBudget σ ((log x)^A) (x*(log x)^A) (1 / rate x A) →
      (∀ j, DilationBudget (F j) A (x*(log x)^A) ε) →
      δ*x ≤ ‖anchoredSum a₀ b₀ a b σ.value (fun j => (F j).value) w I‖ →
      LargeTwistAt x σ A :=
  robust_array_inverse New.grh h₀ ha hsep hM hδ
end

section
open Chowla Chowla.Ladder LastBlock
variable {γ c a b B C : ℝ}

theorem LastBlock.terminal_malcev_unconditional
    {X Z : ℕ → ℝ} {σ : ℕ → Signal} (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C) (j k m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, MalcevRow (X i) (Z i) (σ i) a b B C j k m η :=
  terminal_malcev New.grh hs hn ha hb hB hC j k m

theorem LastBlock.uniform_malcev_unconditional
    (hγ : 0 < γ) (hc : 0 < c) (ha : 0 < a) (hb : 1000000 ≤ b)
    (hB : b ≤ B) (hC : 0 < C) (E : ℝ) (j k m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (X Z : ℕ → ℝ) (σ : ℕ → Signal), Tendsto X atTop atTop →
      PrimeAction X σ γ → TwistSavings X σ c → Near X Z E →
      ∀ᶠ i in atTop, MalcevRow (X i) (Z i) (σ i) a b B C j k m η :=
  uniform_malcev New.grh hγ hc ha hb hB hC E j k m

theorem LastBlock.finite_malcev_unconditional
    (hγ : 0 < γ) (hc : 0 < c) (ha : 0 < a) (hb : 1000000 ≤ b)
    (hB : b ≤ B) (hC : 0 < C) (E : ℝ) (j k m : ℕ) :
    ∃ A η : ℝ, 2 ≤ A ∧ 0 < η ∧ η ≤ 1/A ∧ ∀ᶠ x : ℝ in atTop, ∀ σ : Signal,
      RowPrimes x σ γ → RowTwists x σ A c →
      ∀ z : ℝ, 1 < z → |log z - log x| ≤ E * (R x)^2 →
        MalcevRow x z σ a b B C j k m η :=
  finite_malcev New.grh hγ hc ha hb hB hC E j k m
end

section
open Chowla Chowla.Ladder LastBlock LastBlock.Rounding
variable {a b B C : ℝ}

theorem LastBlock.terminal_real_unconditional
    {X Z : ℕ → ℝ} {σ : ℕ → Signal} (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C) (j k m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, ∀ (p q h : ℝ) (S : Finset ℕ),
      RealParameters (X i) (Z i) p q h S a b B C →
      sliding (σ i) (Z i) S (band q) j k m h (p^η) ≤ 1/p^η :=
  terminal_real New.grh hs hn ha hb hB hC j k m

theorem LastBlock.uniform_real_unconditional
    {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) (ha : 0 < a) (hb : 1000000 ≤ b)
    (hB : b ≤ B) (hC : 0 < C) (E : ℝ) (j k m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (X Z : ℕ → ℝ) (σ : ℕ → Signal), Tendsto X atTop atTop →
      PrimeAction X σ γ → TwistSavings X σ c → Near X Z E →
      ∀ᶠ i in atTop, RealRow (X i) (Z i) (σ i) a b B C j k m η :=
  uniform_real New.grh hγ hc ha hb hB hC E j k m

theorem LastBlock.finite_real_unconditional
    {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) (ha : 0 < a) (hb : 1000000 ≤ b)
    (hB : b ≤ B) (hC : 0 < C) (E : ℝ) (j k m : ℕ) :
    ∃ A η : ℝ, 2 ≤ A ∧ 0 < η ∧ η ≤ 1/A ∧ ∀ᶠ x : ℝ in atTop, ∀ σ : Signal,
      RowPrimes x σ γ → RowTwists x σ A c →
      ∀ z : ℝ, 1 < z → |log z - log x| ≤ E*(R x)^2 →
        RealRow x z σ a b B C j k m η :=
  finite_real New.grh hγ hc ha hb hB hC E j k m
end

section
open Chowla MeasureTheory LimitLaw
variable {X Y : ℕ → ℝ} {s : ℕ → Signal} {H : ℕ → ℕ} {T ε : ℝ}

theorem local_malcev_unconditional
    (hs : ArrayControl X s) (hy : Comparable X Y)
    (hh : Tendsto H atTop atTop) (hle : ∀ᶠ i in atTop, (H i:ℝ) ≤ Y i)
    (k m : ℕ) (ht : exp 1 ≤ T) :
    Tendsto (fun i => malcevAverage (s i) k m T (Y i) (H i)) atTop (𝓝 0) :=
  local_malcev New.grh hs hy hh hle k m ht

theorem LimitLaw.marked_malcev_unconditional
    (k m : ℕ) {B : ℝ} (hB : exp 1 ≤ B) (hε : 0 < ε) :
    ∀ᶠ P : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsFiniteMeasure μ] {T : Slice Ω} {X : ℕ → ℝ} {s : ℕ → Signal} {d : ℕ → ℕ → ℂ},
      ArrayControl X s → (∀ i n, 0 < n → ‖d i n‖ = 1) →
      IsLimit μ T X s d → 2*T.hi ≤ 5*T.lo →
      Integrable (markedClass (Malcev.Word k m B) T P) μ ∧
        |∫ y, markedClass (Malcev.Word k m B) T P y ∂μ| < ε :=
  marked_malcev New.grh k m hB hε
end

end
end AffineElliott
