module

public import AffineElliott.KernelComponent

/-! # A common horizontal obstruction gives a lower-dimensional model -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open OAI.Erdos3.RationalFilteredNilmanifold Module
open scoped TensorProduct NNReal
open Chowla Chowla.Horizontal

open Chowla.Terminal Chowla.Direct Chowla.Levels
open Chowla.Horizontal
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d e A a u : ℕ} {p q : ℝ}
  {G : Geometry s d} {χ : G.L →ₗ[ℚ] ℚ} {hc : Subdirect.Horizontal χ}
  {E : RationalFilteredNilmanifold (kernel hc) s e}
  [TopologicalSpace (ℝ ⊗[ℚ] (kernel hc))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (kernel hc))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (kernel hc))] [T2Space (ℝ ⊗[ℚ] (kernel hc))]

theorem one_kernel_test {D : Scene} {f : Word} {T : Nil G}
    (hE : KernelModel G.model p hc E) (hp : 1 ≤ p) (hq : horizontalLoss s d A * p ≤ q)
    {U : G.L} {k : ℕ} (hU : χ U = 1) (hk : 0 < k) (hk' : (k:ℝ) ≤ exp (p+1))
    (hu : ∀ i, RationalHeightLE (G.model.basis.repr U i) ⌈exp p⌉₊)
    (hg : (fun i => G.model.basis.repr U i) ∈ denominatorGrid k)
    (hf : Native G D.h p u f T) (hl : D.Large (exp p) u f)
    (ha : Approx χ T A u D.h (exp p)) :
    ∃ g, NativeTest (lowerGeometry (G := G) E A) D.h q u g ∧ D.Large (exp q) u g := by
  obtain ⟨R,m,hm,hmp,hR⟩ := ha
  obtain ⟨P,hP,he,hv⟩ := residual hU T.orbit R hm hR
  have hM := period_bound hf.complexity.1 hk' hmp
  obtain ⟨_,hperiod,hsize⟩ := kernel_price hp hq hM
  choose S hs hn hem using kernel_component hE hp hq T hf.complexity hU hu hg hk hm hM R hP he hv
  have hm' := Nat.mul_pos (Nat.mul_pos G.model.grid_pos hk) hm
  exact piece_select (E := lowerGeometry (G := G) E A)
    (parts_pos _ _) hm' hf hl (exp_pos p).le (exp_pos _).le
    (err_bound (zero_le_one.trans hp)) hperiod hsize S hs (fun i => (hn i).trans_le hf.norm) hem

/-- The same kernel geometry works at every retained vertex. Its degree
depends only on the old degree and that of the polynomial approximation. -/
theorem horizontal_step {D : Scene} (G : Geometry s d) (χ : G.L →ₗ[ℚ] ℚ)
    (hc : Subdirect.Horizontal χ) (hn : χ ≠ 0)
    (hb : ∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ p)
    (hy : 0 < D.Y) (hp : 1 ≤ p) (hq : horizontalLoss s d A * p ≤ q)
    (h : D.Many (exp p) (fun u f => ∃ T : Nil G, Native G D.h p u f T ∧
      Approx χ T A u D.h (exp p))) :
    ∃ d' : ℕ, d' < d ∧ ∃ G' : Geometry (step s A) d',
      D.Many (exp q) (NativeTest G' D.h q) := by
  have hp' := zero_le_one.trans hp
  have hD := Horizontal.geometry_of_many hy h
  obtain ⟨U,k,hU,hk,hk',hu,hg⟩ := pivot G.model.basis hn hp' hb
  obtain ⟨E,_,hl,hE,he⟩ := fixed_subalgebra G.model (kernel hc) _
    (project_span G.model.basis hc U hU) (p:=4*(p+1)) (by linarith)
    (hD.mono G.model (by linarith)) (project_height G.model.basis hp' hb hu)
  have hgl : (subDegree d:ℝ)*(4*(p+1)) ≤ kernelLoss d*p := by
    unfold kernelLoss
    linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (subDegree d)) hp]
  have hdim := kernel_lt G.model hc hn
  have hcommon : KernelModel G.model p hc E := ⟨hdim,hl.le,hE.mono E hgl,he⟩
  let : FiniteDimensional ℚ (kernel hc) := E.basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (kernel hc))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (kernel hc)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (kernel hc)) := realification_moduleTopology_t2 E.basis
  have hpq : p ≤ q := (kernel_price hp hq (M := 0) (by rw [Nat.cast_zero]; exact (exp_pos _).le)).1
  refine ⟨_,hdim,lowerGeometry (G := G) E A,h.transfer (exp_le_exp.mpr hpq) ?_⟩
  rintro u f hlarge ⟨T,hf,ha⟩
  exact one_kernel_test hcommon hp hq hU hk hk' hu hg hf hlarge ha

end LastBlock

end
end AffineElliott
end
