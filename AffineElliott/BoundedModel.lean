module

public import AffineElliott.FixedModel

/-! # Polynomial selection across a bounded range of dimensions -/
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

def modelCost (s m : ℕ) := 7 * commonCost s m + 2

theorem commonCost_mono (s : ℕ) {d m : ℕ} (h : d ≤ m) : commonCost s d ≤ commonCost s m := by
  unfold commonCost coverCost coordinateCost
  gcongr

theorem modelCost_min (s m : ℕ) : 2 ≤ modelCost s m := by
  unfold modelCost
  linarith only [commonCost_one s m]

/-- Adapted from CommonVariableDimensionNiltests. First keep one
dimension. All subsequent losses are linear in log complexity. -/
theorem bounded_common_model (s m : ℕ) :
    ∀ {G σ : Type*} {L : G → Type*}
      [∀ h, LieRing (L h)] [∀ h, LieAlgebra ℚ (L h)]
      [∀ h, TopologicalSpace (ℝ ⊗[ℚ] L h)] [∀ h, IsTopologicalAddGroup (ℝ ⊗[ℚ] L h)]
      [∀ h, ContinuousSMul ℝ (ℝ ⊗[ℚ] L h)] [∀ h, T2Space (ℝ ⊗[ℚ] L h)] {d : G → ℕ}
      (_hd : ∀ h, d h ≤ m) (D : ∀ h, RationalFilteredNilmanifold (L h) s (d h)) {w : σ → ℕ}
      (T : ∀ h, (D h).Niltest w) (H : Finset G), H.Nonempty →
      ∀ {p : ℝ}, 1 ≤ p → (∀ h, (T h).ComplexityLE p) →
      ∃ h₀ ∈ H, ∃ E : RationalFilteredNilmanifold (L h₀) s (d h₀),
        E.GeometryComplexityLE (modelCost s m * p) ∧
        ∃ (H' : Finset G) (S : G → E.Niltest w),
          H' ⊆ H ∧ h₀ ∈ H' ∧ Real.exp (-(modelCost s m * p)) * H.card ≤ (H'.card : ℝ) ∧
          ∀ h ∈ H', (S h).ComplexityLE (modelCost s m * p) ∧ (S h).normBound = (T h).normBound ∧
            (∀ x : σ → ℤ, (S h).eval x = (T h).eval x) ∧
            ((T h).UnitIntervalValued → (S h).UnitIntervalValued) := by
  classical
  intro G σ L _ _ _ _ _ _ d hd D w T H hH p hp hT
  have hpexp : p ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  obtain ⟨hbase, _, H₀, hsub₀, hhbase, hsame, hlarge₀⟩ :=
    exists_common_bounded_moduli H hH (fun h (_ : Unit) => d h) (zero_le_one.trans hp)
      (fun h _ _ => (hT h).1.1.trans hpexp)
  have hdim (h : {h // h ∈ H₀}) : d h.val = d hbase := congrFun (hsame h.val h.property) ()
  let D₀ := fun h : {h // h ∈ H₀} => (D h.val).castDimension (hdim h)
  let T₀ := fun h : {h // h ∈ H₀} => (T h.val).castDimension (hdim h)
  have hT₀ (h : {h // h ∈ H₀}) : (T₀ h).ComplexityLE p :=
    ((T h.val).castDimension_complexity (hdim h) p).mpr (hT h.val)
  obtain ⟨a, _, E₀, hE₀, H₁, S₁, _, ha, hlarge₁, hS₁⟩ :=
    fixed_common_model s (d hbase) D₀ T₀ Finset.univ ⟨⟨hbase, hhbase⟩, Finset.mem_univ _⟩ hp hT₀
  let q := 7 * commonCost s (d hbase) * p
  have hq : q ≤ 7 * commonCost s m * p := by
    unfold q
    have hmon := commonCost_mono s (hd hbase)
    gcongr
  have hbud : q + (p+1) ≤ modelCost s m * p := by
    unfold modelCost
    linarith only [hq,hp]
  have hqC : 7 * commonCost s (d hbase) * p ≤ modelCost s m * p :=
    le_trans (show q ≤ q + (p+1) by linarith only [hp]) hbud
  let E := E₀.castDimension (hdim a).symm
  let H' := H₁.image Subtype.val
  let S : G → E.Niltest w := fun h => if hh : h ∈ H₀ then
    (S₁ ⟨h, hh⟩).castDimension (hdim a).symm else Niltest.const E w 0
  have hcard : H'.card = H₁.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hcard₀ : (Finset.univ : Finset {h // h ∈ H₀}).card = H₀.card := by simp
  have hlarge₀' : Real.exp (-(p + 1)) * H.card ≤ (H₀.card : ℝ) := by
    simpa only [Fintype.card_unit, Nat.cast_one, mul_one] using hlarge₀
  have hlarge₁' : Real.exp (-q) * H₀.card ≤ (H'.card : ℝ) := by
    rw [hcard]
    simpa only [hcard₀] using hlarge₁
  refine ⟨a.val, hsub₀ a.property, E,
    (E₀.castDimension_geometry (hdim a).symm _).mpr (hE₀.mono E₀ hqC), H', S, ?_, ?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hh
    exact hsub₀ g.property
  · exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  · calc
      Real.exp (-(modelCost s m * p)) * H.card ≤ Real.exp (-(q + (p + 1))) * H.card :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hbud)) (Nat.cast_nonneg _)
      _ = Real.exp (-q) * (Real.exp (-(p + 1)) * H.card) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-q) * H₀.card := mul_le_mul_of_nonneg_left hlarge₀' (Real.exp_pos _).le
      _ ≤ H'.card := hlarge₁'
  · intro h hh
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hh
    have hSg := hS₁ g hg
    dsimp only [S]
    rw [dite_eq_left g.property]
    refine ⟨((S₁ g).castDimension_complexity (hdim a).symm _).mpr (hSg.1.mono hqC), ?_, ?_, ?_⟩
    · calc
        _ = (S₁ g).normBound := (S₁ g).castDimension_normBound _
        _ = (T₀ g).normBound := hSg.2.1
        _ = (T g.val).normBound := (T g.val).castDimension_normBound _
    · intro x
      calc
        _ = (S₁ g).eval x := (S₁ g).castDimension_eval _ x
        _ = (T₀ g).eval x := hSg.2.2.1 x
        _ = (T g.val).eval x := (T g.val).castDimension_eval _ x
    · intro ht
      apply ((S₁ g).castDimension_unit_interval (hdim a).symm).mpr
      apply hSg.2.2.2
      exact ((T g.val).castDimension_unit_interval (hdim g)).mpr ht

end LastBlock

end
end AffineElliott
end
