module

public import AffineElliott.FixedPigeonhole

/-! # A common model in fixed dimension preserves polynomial complexity -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/- The geometric constructions in these fixed-dimension estimates are
adapted from OpenAI math/lean, revision 0a7d702ba75d (Apache 2.0), via
the port in OAI/Combinatorics/Progressions. See NOTICE and the comments
on the individual bounds. The variable-dimension estimates are unchanged. -/
namespace LastBlock
open OAI OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open scoped TensorProduct NNReal

section

variable {σ L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {E : RationalFilteredNilmanifold M s d}
  (e : NativeModelEquiv D E) {w : σ → ℕ}

/-- In the change of common coordinates the Lipschitz multiplier is
only twice (2d+1). This improves the generic transport budget. -/
theorem fixed_transport (T : D.Niltest w) {p : ℝ} (hp : 1 ≤ p)
    (hT : T.ComplexityLE p) (hE : E.GeometryComplexityLE p) :
    (e.transport T).ComplexityLE (7*p) := by
  have hK : (coordinateLipschitzBound d d 1 : ℝ) ≤ exp (6*p) := by
    unfold coordinateLipschitzBound
    push_cast
    linarith only [hp,hE.1,add_one_le_exp (6*p)]
  have h1 : 1 ≤ exp (6*p) := Real.one_le_exp_iff.mpr (by linarith)
  refine ⟨hE.mono E (by linarith), ?_⟩
  change log (2 + (T.normBound : ℝ) +
    (T.lipBound : ℝ) * coordinateLipschitzBound d d 1) ≤ 7*p
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  calc
    _ ≤ (2 + (T.normBound : ℝ)) * exp (6*p) + (T.lipBound : ℝ) * exp (6*p) :=
      add_le_add (le_mul_of_one_le_right (by positivity) h1)
        (mul_le_mul_of_nonneg_left hK T.lipBound.coe_nonneg)
    _ = (2 + (T.normBound : ℝ) + (T.lipBound : ℝ)) * exp (6*p) := by ring
    _ ≤ exp p * exp (6*p) :=
      mul_le_mul_of_nonneg_right (Niltest.observable_budget hT) (Real.exp_pos _).le
    _ = exp (7*p) := by rw [← exp_add]; congr 1; ring

end

/-- Adapted from CommonVariableDimensionNiltests with a fixed dimension.
Both the retained fraction and the final Lipschitz bound are polynomial
in the initial complexity exp p. Values agree at every argument. -/
theorem fixed_common_model (s d : ℕ) :
    ∀ {G σ : Type*} {L : G → Type*}
      [∀ h, LieRing (L h)] [∀ h, LieAlgebra ℚ (L h)]
      [∀ h, TopologicalSpace (ℝ ⊗[ℚ] L h)] [∀ h, IsTopologicalAddGroup (ℝ ⊗[ℚ] L h)]
      [∀ h, ContinuousSMul ℝ (ℝ ⊗[ℚ] L h)] [∀ h, T2Space (ℝ ⊗[ℚ] L h)]
      (D : ∀ h, RationalFilteredNilmanifold (L h) s d) {w : σ → ℕ}
      (T : ∀ h, (D h).Niltest w) (H : Finset G), H.Nonempty →
      ∀ {p : ℝ}, 1 ≤ p → (∀ h, (T h).ComplexityLE p) →
      ∃ h₀ ∈ H, ∃ E : RationalFilteredNilmanifold (L h₀) s d,
        E.GeometryComplexityLE (7 * commonCost s d * p) ∧
        ∃ (H' : Finset G) (S : G → E.Niltest w),
          H' ⊆ H ∧ h₀ ∈ H' ∧ Real.exp (-(7 * commonCost s d * p)) * H.card ≤ (H'.card : ℝ) ∧
          ∀ h ∈ H', (S h).ComplexityLE (7 * commonCost s d * p) ∧ (S h).normBound = (T h).normBound ∧
            (∀ x : σ → ℤ, (S h).eval x = (T h).eval x) ∧
            ((T h).UnitIntervalValued → (S h).UnitIntervalValued) := by
  classical
  intro G σ L _ _ _ _ _ _ D w T H hH p hp hT
  let q := commonCost s d * p
  have hpq : p ≤ q := le_mul_of_one_le_left (by linarith) (commonCost_one ..)
  have hq := hp.trans hpq
  have hbud : 7*q ≤ 7 * commonCost s d * p := by unfold q; rw [mul_assoc]
  have hqC : q ≤ 7 * commonCost s d * p := (by linarith only [hq] : q ≤ 7*q).trans hbud
  obtain ⟨B, Λ, hB, hin, hout, hcover, h₀, hh₀, H', hsub, hh₀', hsame, hlarge⟩ :=
    fixed_integral_models D H hH hp (fun h => (hT h).1)
  let E₀ := (D h₀).withLattice (Λ h₀) (B h₀) (hB h₀) (hin h₀) (hout h₀)
  have hE₀ : E₀.GeometryComplexityLE q := (hcover h₀).2.2
  have hbuild (h : {h // h ∈ H'}) : ∃ S : E₀.Niltest w,
      S.ComplexityLE (7 * commonCost s d * p) ∧ S.normBound = (T h.val).normBound ∧
      (∀ x : σ → ℤ, S.eval x = (T h.val).eval x) ∧
      ((T h.val).UnitIntervalValued → S.UnitIntervalValued) := by
    let E₁ := (D h.val).withLattice (Λ h.val) (B h.val) (hB h.val) (hin h.val) (hout h.val)
    have hE₁ : E₁.GeometryComplexityLE q := (hcover h.val).2.2
    have hcode : E₁.rationalModelCoordinates = E₀.rationalModelCoordinates := (hsame h.val h.property).2
    have hcoords₁ : bchSubgroupCoordinates E₁.basis E₁.lattice = scaledIntegerGrid (B h₀) := by
      change bchSubgroupCoordinates (D h.val).basis (Λ h.val) = _
      rw [(hcover h.val).2.1, (hsame h.val h.property).1]
    let e := nativeModelEquivOfCoordinates E₁ E₀ hcode (B h₀) hcoords₁ (hcover h₀).2.1
    let T₁ := (T h.val).onSublattice (Λ h.val) (B h.val) (hB h.val)
      (hin h.val) (hout h.val) (hcover h.val).1
    have hT₁ : T₁.ComplexityLE q := (T h.val).onSublattice_complexity
      (Λ h.val) (B h.val) (hB h.val) (hin h.val) (hout h.val) (hcover h.val).1
      ((hT h.val).mono hpq) hE₁
    refine ⟨e.transport T₁, (fixed_transport e T₁ hq hT₁ hE₀).mono hbud, rfl, ?_, ?_⟩
    · intro x
      exact e.transport_eval T₁ x
    · intro ht
      apply e.transport_unit_interval
      exact (T h.val).onSublattice_unit_interval (Λ h.val) (B h.val) (hB h.val)
        (hin h.val) (hout h.val) (hcover h.val).1 ht
  choose S hS using hbuild
  let S₀ : G → E₀.Niltest w := fun h =>
    if hh : h ∈ H' then S ⟨h, hh⟩ else Niltest.const E₀ w 0
  refine ⟨h₀, hh₀, E₀, hE₀.mono E₀ hqC, H', S₀, hsub, hh₀', ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hlarge
  · intro h hh
    simpa only [S₀, dite_eq_left hh] using hS ⟨h, hh⟩

end LastBlock

end
end AffineElliott
end
