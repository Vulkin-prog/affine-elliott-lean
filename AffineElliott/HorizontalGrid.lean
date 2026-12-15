module

public import AffineElliott.PairedOrbit

/-! # Uniform horizontal approximation from a single self-comparison -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla Chowla.Direct Chowla.Terminal Chowla.StepDrop Chowla.Pair
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open scoped TensorProduct BigOperators NNReal
namespace FH

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d : ℕ} {G : Geometry s d} {T : Nil G}

open Subdirect VectorPolynomial PrimeTwist.Spectrum
variable {K : LieSubalgebra ℚ (Bool → G.L)} {p q j b : ℕ} {χ α β : G.L →ₗ[ℚ] ℚ}
    {g E B V : JointPath G}

/-- Data remaining after fixing the rational subgroup on an edge. The
cofactor interval has been enlarged to contain all the interpolation nodes. -/
structure Edge (G : Geometry s d) (K : LieSubalgebra ℚ (Bool → G.L))
    (p q : ℕ) (R : ℝ) where
  h : ℕ
  b : ℕ
  m : ℕ
  test : Nil G
  E : JointPath G
  B : JointPath G
  V : JointPath G
  valid : 0 < h
  left : b ≤ h
  slow : (square G).filtration.PolynomialSlowBound (square G).basis wt
    (fun _ => ((s:ℝ)+1)*h) (exp R) E
  pos : 0 < m
  bound : (m:ℝ) ≤ exp R
  grid : (square G).filtration.PolynomialRationalGrid (square G).basis wt m V
  middle : Inside (square G) K B
  first : Aligned G (E*B*V) false b q test
  second : Aligned G (E*B*V) true b p test

variable {R : ℝ}

def Edge.part (i : Bool) (α : G.L →ₗ[ℚ] ℚ) (z : Edge G K p q R) (t : ℝ) :=
  Forbidden.value i α z.E (t-z.b) + Forbidden.value i α z.V (t-z.b)

theorem Edge.gridded (i : Bool) (α : G.L →ₗ[ℚ] ℚ) :
    Gridded s (fun z : Edge G K p q R => s*(z.h:ℝ)) (Edge.part i α) := by
  obtain ⟨r,hr⟩ := Set.finite_range (fun j => rationalLogHeight (α (G.model.basis j)))
    |>.bddAbove
  let M := arrayDenominator (fun j => α (G.model.basis j))
  let B := exp R * M
  let L := Forbidden.terms s * (d*(exp R * exp r))
  refine ⟨max 1 (max B (B*L)),le_max_left ..,fun z => ?_⟩
  obtain ⟨V',hV',hv⟩ := Forbidden.translate_grid z.grid z.b i α
  obtain ⟨D,hD⟩ := Forbidden.value_grid i α z.pos hV'
  have hm : ((z.m*M:ℕ):ℝ) ≤ B := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right z.bound (Nat.cast_nonneg _)
  refine ⟨z.m*M,D,Nat.mul_pos z.pos (arrayDenominator_pos _),
    hm.trans ((le_max_left ..).trans (le_max_right ..)),fun t ht => ?_⟩
  apply le_trans _ ((le_max_right ..).trans (le_max_right ..))
  have hp := z.valid
  have hb : (z.b:ℝ) ≤ z.h := Nat.cast_le.mpr z.left
  have ht' : |t-z.b| ≤ 2*(((s:ℝ)+1)*z.h) := by
    have hn : 0 ≤ (s:ℝ)*z.h := by positivity
    rw [abs_le]
    constructor <;> linarith [ht.1,ht.2,Nat.cast_nonneg (α:=ℝ) z.b]
  have hs := Forbidden.value_slow i (χ:=α) (by positivity) (fun j => hr (Set.mem_range_self j))
    z.slow ht'
  have h' : rightEval s D t = ((z.m*M:ℕ):ℝ) * Forbidden.value i α V' t := (hD t).symm
  rw [Edge.part,hv,h',mul_add,add_sub_cancel_right,abs_mul,Nat.abs_cast]
  exact mul_le_mul hm hs (abs_nonneg _) ((Nat.cast_nonneg _).trans hm)

theorem mixed_grid (hs : 1 ≤ s) (h : LiftAt K p q j χ α β) :
    Gridded s (fun z : Edge G K p q R => s*(z.h:ℝ))
      (fun z => coeffEval s (orbitMix p q α β z.test)) := by
  apply ((Edge.gridded false α).add (Edge.gridded true β)).congr
  intro z t
  rw [orbitMix_eval,h.decompose hs rfl z.middle z.first z.second]
  rfl

theorem horizontal_grid (hs : 1 ≤ s) (R : ℝ)
    (h : Submodule.span ℚ (paired K p q 0) ≠ ⊤) :
    ∃ (χ : G.L →ₗ[ℚ] ℚ) (C : ℝ), χ ≠ 0 ∧ Subdirect.Horizontal χ ∧ 1 ≤ C ∧
      ∀ z : Edge G K p q R, Chowla.Horizontal.Approx χ z.test s 1 z.h C := by
  obtain ⟨χ,hχ,hχ',hl⟩ := horizontal_lifts h
  have he : Gridded s (fun z : Edge G K p q R => (z.h:ℝ))
      (fun z => coeffEval s (coef χ z.test)) := by
    apply gridded_polynomial s (fun z => Nat.cast_nonneg _)
    intro j hj _
    obtain ⟨α,β,h⟩ := hl j hj
    exact ⟨fun z => orbitMix p q α β z.test,fun z => h.real _,mixed_grid hs h⟩
  obtain ⟨C,hC,h⟩ := he
  refine ⟨χ,C,hχ,hχ',hC,fun z => ?_⟩
  obtain ⟨m,D,hm,hb,hg⟩ := h z
  refine ⟨D,m,hm,hb,fun n hn => ?_⟩
  rw [← Forbidden.orbit_nat,orbit_as_sum]
  have hn' : n ≤ z.h := by rw [mem_Ico] at hn;omega
  exact hg _ ⟨Nat.cast_nonneg _,Nat.cast_le.mpr hn'⟩

end FH

end
end AffineElliott
end
