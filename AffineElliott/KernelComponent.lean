module

public import AffineElliott.KernelObservable
public import Chowla.Horizontal.Descent

/-! # Freezing on time slices and congruence classes at power cost -/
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

open Chowla.PrimeTwist.Spectrum

def horizontalLoss (s d A : ℕ) : ℝ :=
  observableLoss s d + ((⌈freezeCost (s+A)⌉₊ : ℝ) + 24)

theorem horizontal_budget {s d A : ℕ} {p q : ℝ} (hp : 1 ≤ p)
    (hc : horizontalLoss s d A *p ≤ q) :
    observableLoss s d*p ≤ q ∧ base (s+A) p + 1 + 1 + p + 3*(p+1) ≤ q := by
  have ho := observable_pos s d
  have hf := Nat.cast_nonneg (α:=ℝ) ⌈freezeCost (s+A)⌉₊
  unfold horizontalLoss at hc
  unfold base
  constructor <;> linarith [le_mul_of_one_le_right hf hp,le_mul_of_one_le_right ho.le hp]

theorem kernel_price {s d A : ℕ} {p q : ℝ} (hp : 1 ≤ p)
    (hc : horizontalLoss s d A *p ≤ q)
    {M : ℕ} (hM : (M:ℝ) ≤ exp (3*(p+1))) :
    p ≤ q ∧ (M:ℝ)*exp p ≤ exp q ∧ 2*exp p*(parts (s+A) p*M:ℕ) ≤ exp q := by
  have hc' := (horizontal_budget hp hc).2
  have hb : 0 ≤ base (s+A) p := by unfold base; positivity
  have hJ := ceil_exp_le_exp_add_one hb
  refine ⟨by linarith,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_right hM (exp_pos p).le).trans
    rw [← exp_add,exp_le_exp]
    linarith
  · have h₂ : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    rw [Nat.cast_mul]
    unfold parts
    calc
      _ ≤ exp 1 * exp p * (exp (base (s+A) p+1) * exp (3*(p+1))) := by gcongr
      _ ≤ _ := by rw [← exp_add,← exp_add,← exp_add,exp_le_exp]; linarith

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]
  {s d e u h k m A a : ℕ} {χ : L →ₗ[ℚ] ℚ} {U : L}
  {D : RationalFilteredNilmanifold L s d} {p q : ℝ}
  {hc : Subdirect.Horizontal χ}

/-- All image and complexity hypotheses hold on the same quotient
for the entire family of orbits. -/
structure KernelModel (D : RationalFilteredNilmanifold L s d) (p : ℝ)
    (hc : Subdirect.Horizontal χ)
    (E : RationalFilteredNilmanifold (kernel hc) s e) : Prop where
  dim : e < d
  lattice : E.lattice ≤ D.lattice.comap (NilpotentLieBCHGroup.map
    (hnil := E.filtration.lowerCentralSeries_eq_bot) (kernel hc).incl)
  geometry : E.GeometryComplexityLE (kernelLoss d*p)
  height : ∀ i j, rationalLogHeight (D.basis.repr (E.basis i : L) j) ≤ 4*(p+1)+1

variable {E : RationalFilteredNilmanifold (kernel hc) s e}

theorem KernelModel.comap (h : KernelModel D p hc E) (r : ℕ) :
    (slowModel E r).lattice ≤ D.lattice.comap (mapOfSteps
      (hL := (slowModel E r).filtration.lowerCentralSeries_eq_bot) (kernel hc).incl) := by
  intro x hx
  exact h.lattice (slowModel_lattice E r hx)

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] (kernel hc))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (kernel hc))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (kernel hc))] [T2Space (ℝ ⊗[ℚ] (kernel hc))]

theorem kernel_component (hE : KernelModel D p hc E) (hp : 1 ≤ p) (hq : horizontalLoss s d A * p ≤ q)
    (T : D.Niltest wt) (hT : T.ComplexityLE p)
    (hU : χ U = 1) (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈exp p⌉₊)
    (hg : (fun i => D.basis.repr U i) ∈ denominatorGrid k) (hk : 0 < k)
    (hm : 0 < m) (hM : ((D.grid*k*m:ℕ):ℝ) ≤ exp (3*(p+1)))
    (R : ℕ → ℤ) {P : Polynomial ℝ} (hP : P.natDegree ≤ s+A)
    (he : ∀ n : ℕ, P.eval (n:ℝ) =
      Subdirect.realForm χ (atN T.orbit n).coord - rightEval A R n / m)
    (hv : ∀ n ∈ Ico u (u+h), |P.eval (n:ℝ)| ≤ exp p)
    (i : ℕ × ℕ) :
    ∃ S : (slowModel E (s*(s+A+1))).Niltest wt,
      S.ComplexityLE q ∧ S.normBound = T.normBound ∧
      ∀ n ∈ Ico u (u+h), bucket u h (parts (s+A) p) n = i.1 →
        n%(D.grid*k*m) = i.2 → ‖T.eval (fun _ => n) - S.eval (fun _ => n)‖ ≤ err p := by
  obtain ⟨c,hc',hfreeze⟩ := freeze hP (exp_pos p).le hv (exp_pos _) (parts_bound (s+A) p) i.1
  obtain ⟨b,hb,v,hv'⟩ := class_orbit hc E hU hg hk T.orbit R hm he i.2
  let r := s*(s+A+1)
  let g := line D.filtration U (c+b)
  have hb' : |b| ≤ exp (3*(p+1)) := hb.trans hM
  obtain ⟨S,hS,hn,he'⟩ := fixed_pull (kernel hc).incl hp (hE.comap r)
    (slowModel_geometry E r hE.geometry) hE.dim.le hE.height T hT g
    (shift_bound (zero_le_one.trans hp) hu hc' hb') v
  refine ⟨S,hS.mono (horizontal_budget hp hq).1,hn,fun n hmem hi hres => ?_⟩
  let z := inclusion D.filtration hc (slowModel E r).filtration (atN v n)
  rw [he']
  change ‖T.observable (QuotientGroup.mk (atN T.orbit n)) -
    T.observable (QuotientGroup.mk (g*z))‖ ≤ _
  rw [hv' n hres]
  refine (line_observable (zero_le_one.trans hp) hT hu (P.eval (n:ℝ)+b) (c+b) z).trans ?_
  rw [add_sub_add_right_eq_sub,← err_eq]
  exact mul_le_mul_of_nonneg_left (hfreeze n hmem hi) (exp_pos _).le

end LastBlock

end
end AffineElliott
end
