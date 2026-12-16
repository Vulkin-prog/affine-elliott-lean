module

public import AffineElliott.MalcevOrbit
public import AffineElliott.MalcevMetric
public import AffineElliott.CommonTerminal

/-! # Tests specified entirely by Mal'cev data and real polynomials -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Malcev
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open BCHCoordinates QuotientGroup LastBlock
open scoped TensorProduct BigOperators
variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {d k : ℕ}
  {e : Basis (Fin d) ℚ L} {p : ℝ}

open Chowla Chowla.Terminal Chowla.Direct
open Chowla.Levels (Word)
open scoped NNReal
variable {u r m : ℕ} {T : ℝ} {f : Word}

/-- Mal'cev coordinates of the second kind for a trajectory with the
given real polynomial coordinates of the first kind. -/
def pathInteger (e : Basis (Fin d) ℚ L) (P : Fin d → Polynomial ℝ) (n : ℤ) :=
  expToMalcev (coeff e) (fun i => (P i).eval (n:ℝ))

def path (e : Basis (Fin d) ℚ L) (P : Fin d → Polynomial ℝ) (n : ℕ) :=
  expToMalcev (coeff e) (fun i => (P i).eval (n:ℝ))

/-- In the Green--Tao convention the cost of a single left displacement
is at most the maximum of the absolute Mal'cev coordinates. Here the sum
is allowed, so the result also covers this larger class. The start, the
interval, the periodic multiplier, the geometry and the orbit are local. -/
def TestOn (e : Basis (Fin d) ℚ L) (k r : ℕ) (T : ℝ) (u : ℕ) (f : Word) : Prop :=
  Flag e ∧ RationalAt e (log T) ∧
  ∃ (P : Fin d → Polynomial ℝ) (F : (Fin d → ℝ) → ℂ),
    (∀ i, (P i).natDegree ≤ k) ∧ (∀ x, ‖F x‖ ≤ 1) ∧
    IsLeftMalcevLip (coeff e) T F ∧ IsRightIntPeriodic (coeff e) F ∧
    ∃ l b q : ℕ, u ≤ l ∧ l ≤ b ∧ b ≤ u+r ∧ 0 < q ∧ (q:ℝ) ≤ T ∧
      ∃ ψ : Word, Function.Periodic ψ q ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
        ∀ n, f n = if n ∈ Ico l b then ψ n * F (path e P n) else 0

/-- No filtered orbit, auxiliary lattice or Riemannian norm appears in
the hypotheses. The rational Lie algebra supplies the structure constants.
The periodicity condition even suffices without a lattice closure hypothesis. -/
def Test (k m r : ℕ) (T : ℝ) (u : ℕ) (f : Word) : Prop :=
  ∃ d ≤ m, ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℚ L) (e : Basis (Fin d) ℚ L),
    TestOn e k r T u f

theorem TestOn.degree (h : TestOn e k r T u f) {k' : ℕ} (hk : k ≤ k') :
    TestOn e k' r T u f := by
  obtain ⟨he,hc,P,F,hP,h⟩ := h
  exact ⟨he,hc,P,F,fun i => (hP i).trans hk,h⟩

namespace Standard
variable {D : RationalFilteredNilmanifold L (step k d) d}
  {F : (Fin d → ℝ) → ℂ} {A : ℝ}

open NilpotentLieBCHGroup
variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

def testCost (k d : ℕ) (A : ℝ) := (coverCost k d:ℝ)+lipCost k d A+2

theorem lip_one (k d : ℕ) (ha : 1 ≤ A) : 1 ≤ lipCost k d A := by
  unfold lipCost logCost
  linarith [Nat.cast_nonneg (α:=ℝ) (metricDegree (step k d) d 2)]

theorem cost_one (k d : ℕ) (ha : 1 ≤ A) : 1 ≤ testCost k d A := by
  unfold testCost
  linarith [coverCost_one k d,lip_one k d ha]

theorem sample_integer (h : Standard D) (hp : 1 ≤ p) (ha : 1 ≤ A) (hl : Localizes d A)
    (hc : RationalAt D.basis p) (hD : D.GeometryComplexityLE (coverCost k d*p))
    (P : Fin d → Polynomial ℝ) (hP : ∀ i, (P i).natDegree ≤ k)
    (hb : ∀ x, ‖F x‖ ≤ 1) (hF : IsLeftMalcevLip (coeff D.basis) (exp p) F)
    (hr : IsRightIntPeriodic (coeff D.basis) F) :
    ∃ S : D.Niltest Chowla.Horizontal.wt, S.ComplexityLE (testCost k d A*p) ∧ S.normBound ≤ 1 ∧
      ∀ n : ℤ, S.eval (fun _ => n) = F (pathInteger D.basis P n) := by
  let K : ℝ≥0 := ⟨exp (lipCost k d A*p),(exp_pos _).le⟩
  let S : D.Niltest Chowla.Horizontal.wt :=
    ⟨h.orbit P,descend D F,1,K,fun x => by simpa [descend] using hb (coords D (Quotient.out x)),
      h.lip hc hp ha hl hb hF hr⟩
  refine ⟨S,⟨hD.mono D ?_,?_⟩,le_rfl,?_⟩
  · apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hp)
    unfold testCost
    linarith [lip_one k d ha]
  · change log (2+(↑(1:ℝ≥0):ℝ)+↑K) ≤ _
    rw [NNReal.coe_one]
    let v := lipCost k d A*p
    have hv : 1 ≤ v := one_le_mul_of_one_le_of_one_le (lip_one k d ha) hp
    have hk : (K:ℝ) = exp v := rfl
    rw [hk,log_le_iff_le_exp (by positivity)]
    have h₂ : 2 ≤ exp p := by linarith [add_one_le_exp p]
    calc
      _ ≤ exp v * (2*2) := by linarith [add_one_le_exp v]
      _ ≤ exp v * (exp p*exp p) := by gcongr
      _ = exp (v+(p+p)) := by rw [exp_add,exp_add]
      _ ≤ exp (testCost k d A*p) := by
        rw [exp_le_exp,testCost,add_mul,add_mul]
        unfold v
        linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (coverCost k d)) (zero_le_one.trans hp)]
  intro n
  rw [Niltest.eval]
  change descend D F (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval
    Chowla.Horizontal.wt (fun _ => n) (h.orbit P))) = _
  rw [h.read hr,coords,h.orbit_log_integer P hP]
  rfl

theorem sample (h : Standard D) (hp : 1 ≤ p) (ha : 1 ≤ A) (hl : Localizes d A)
    (hc : RationalAt D.basis p) (hD : D.GeometryComplexityLE (coverCost k d*p))
    (P : Fin d → Polynomial ℝ) (hP : ∀ i, (P i).natDegree ≤ k)
    (hb : ∀ x, ‖F x‖ ≤ 1) (hF : IsLeftMalcevLip (coeff D.basis) (exp p) F)
    (hr : IsRightIntPeriodic (coeff D.basis) F) :
    ∃ S : D.Niltest Chowla.Horizontal.wt, S.ComplexityLE (testCost k d A*p) ∧ S.normBound ≤ 1 ∧
      ∀ n : ℕ, S.eval (fun _ => n) = F (path D.basis P n) := by
  obtain ⟨S,hS,hn,hev⟩ := h.sample_integer hp ha hl hc hD P hP hb hF hr
  exact ⟨S,hS,hn,fun n => by simpa only [pathInteger,path,Int.cast_natCast] using hev (n:ℤ)⟩

end Standard
end Malcev

end
end AffineElliott
end
