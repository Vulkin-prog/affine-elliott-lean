module

public import AffineElliott.FixedCover

/-! # A common integral lattice with polynomial losses -/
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

def coordinateCost (s d : ℕ) : ℝ := 9 * (d^3 + (s+1)*d^2:ℕ)

def commonCost (s d : ℕ) := coverCost s d + coordinateCost s d

theorem coverCost_le (s d : ℕ) : coverCost s d ≤ commonCost s d := by
  unfold commonCost coordinateCost
  exact le_add_of_nonneg_right (by positivity)

theorem commonCost_one (s d : ℕ) : 1 ≤ commonCost s d :=
  (coverCost_one ..).trans (coverCost_le ..)

/-- The coordinate list has fixed length, so counting it and then the
integral covers costs only a fixed power of exp p. Adapted from
CommonIntegralModelEquivalences and CommonRationalModelCoordinates. -/
theorem fixed_integral_models {s d : ℕ} {G : Type*} {L : G → Type*}
    [∀ h, LieRing (L h)] [∀ h, LieAlgebra ℚ (L h)]
    (D : ∀ h, RationalFilteredNilmanifold (L h) s d) (H : Finset G) (hH : H.Nonempty)
    {p : ℝ} (hp : 1 ≤ p) (hD : ∀ h, (D h).GeometryComplexityLE p) :
    ∃ (B : G → ℕ) (Λ : ∀ h, Subgroup (D h).filtration.Group)
      (hB : ∀ h, 0 < B h)
      (hin : ∀ h, scaledIntegerGrid (B h) ⊆ bchSubgroupCoordinates (D h).basis (Λ h))
      (hout : ∀ h, bchSubgroupCoordinates (D h).basis (Λ h) ⊆ denominatorGrid (B h)),
      (∀ h, Λ h ≤ (D h).lattice ∧
        bchSubgroupCoordinates (D h).basis (Λ h) = scaledIntegerGrid (B h) ∧
        ((D h).withLattice (Λ h) (B h) (hB h) (hin h) (hout h)).GeometryComplexityLE
          (commonCost s d * p)) ∧
      ∃ h₀ ∈ H, ∃ H' : Finset G, H' ⊆ H ∧ h₀ ∈ H' ∧
        (∀ h ∈ H', B h = B h₀ ∧ (D h).rationalModelCoordinates = (D h₀).rationalModelCoordinates) ∧
        exp (-(commonCost s d * p)) * H.card ≤ (H'.card : ℝ) := by
  choose B Λ hB hin hout hBb hΛ hcoords hgeom using fun h => fixed_cover (D h) hp (hD h)
  have h₀' := zero_le_one.trans hp
  obtain ⟨h₁,_,H₁,hsub₁,hh₁,hcodes,hlarge₁⟩ :=
    exists_common_rational_model_coordinates D H hH h₀' (fun h _ => hD h)
  obtain ⟨h₀,hh₀,H',hsub₂,hh₀',hmoduli,hlarge₂⟩ :=
    exists_common_positive_nat H₁ ⟨h₁,hh₁⟩ B (p:=coverCost s d * p)
      (fun h _ => ⟨hB h,hBb h⟩)
  refine ⟨B,Λ,hB,hin,hout,?_,h₀,hsub₁ hh₀,H',hsub₂.trans hsub₁,hh₀',?_,?_⟩
  · intro h
    exact ⟨hΛ h,hcoords h,(hgeom h).mono _ (mul_le_mul_of_nonneg_right (coverCost_le ..) h₀')⟩
  · intro h hh
    exact ⟨hmoduli h hh,(hcodes h (hsub₂ hh)).trans (hcodes h₀ hh₀).symm⟩
  have hcount : 3 * (d^3+(s+1)*d^2:ℕ) * (p+2) ≤ coordinateCost s d * p := by
    unfold coordinateCost
    linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) (d^3+(s+1)*d^2))]
  rw [commonCost,add_mul,neg_add,exp_add,mul_assoc]
  refine (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le).trans hlarge₂
  exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hcount))
    (Nat.cast_nonneg _)).trans hlarge₁

end LastBlock

end
end AffineElliott
end
