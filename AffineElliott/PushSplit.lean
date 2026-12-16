module

public import AffineElliott.PushHeight
public import Chowla.StepDrop.Progression

/-! # Reassemble the factorization with logarithmic costs linear in p -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Slicing
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup Module LastBlock
open scoped TensorProduct
variable {s d a u n : ℕ} {p : ℝ} {ι : Type*} [Fintype ι]

open Chowla.StepDrop OAI.Erdos3.NilpotentLieFiltration
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]
  {D : RationalFilteredNilmanifold L s d} {w : Fin d → ℕ} {H : ℝ}


open VectorPolynomial
variable {K : Type*} [LieRing K] [LieAlgebra ℚ K] {e : ℕ}
    {E : RationalFilteredNilmanifold K s e}


theorem image_split (φ : K →ₗ⁅ℚ⁆ L) (hφ : Filtered E.filtration D.filtration φ.toLinearMap)
    (hp : 1 ≤ p) (hH : 0 < H) (hd : (e:ℝ) ≤ p) (he : e ≤ d)
    (h : MatrixBound E D φ.toLinearMap p)
    {y : PolyGroup E.filtration.realification} {J : LieSubalgebra ℚ K} (hs : Split E y J H p) :
    Split D (push E.filtration D.filtration φ hφ y) (J.map φ) H ((pushDegree d:ℝ)*p) := by
  obtain ⟨x,b,z,hx,ho,hb⟩ := (split_iff E).mp hs
  let f := push E.filtration D.filtration φ hφ
  refine (split_iff D).mpr ⟨f x,f b,f z,?_,?_,?_⟩
  · unfold f
    rw [←map_mul,←map_mul,hx]
  · obtain ⟨hL,m,hm,hm',hR⟩ := ho
    have hp' := zero_le_one.trans hp
    exact ⟨D.filtration.polynomialSlowBound_mono D.basis wt _ (fun _ => hH)
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (push_three d) hp')) _
      (transport_slow E D φ.toLinearMap hφ x hp' hd h hH hL),
      transport_den φ.toLinearMap hφ z hp he h hm hm' hR⟩
  intro α
  unfold f
  rw [realificationLieSubalgebra_map,push_coeff]
  exact ⟨_,hb α,rfl⟩

theorem surrounding (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    (hD : D.GeometryComplexityLE p) (hp : 1 ≤ p) (hH : 0 < H)
    {x y z : PolyGroup D.filtration.realification} {J : LieSubalgebra ℚ L}
    (hx : Outer D H p x z) (hy : Split D y J H p) :
    Split D (x*y*z) J H ((outerDegree s d:ℝ)*p) := by
  obtain ⟨e,b,r,he,ho,hb⟩ := (split_iff D).mp hy
  exact (split_iff D).mpr ⟨x*e,b,r*z,by rw [←he];simp only [mul_assoc],
    outer_product hw hD hp hH hx ho,hb⟩

end Slicing

end
end AffineElliott
end
