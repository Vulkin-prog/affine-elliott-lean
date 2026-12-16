module

public import AffineElliott.PowerPrune
public import AffineElliott.GraphCriterion
public import AffineElliott.SmallGeometry

/-! # Fixed-degree enlargement and polynomial comparison on central characters -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Terminal Chowla.Direct Chowla.StepDrop Chowla.Pair
open Chowla.PrimeTwist.Spectrum Chowla.Forbidden
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Module
open scoped TensorProduct
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff
variable {s d : ℕ} {G : Geometry s d} {p : ℝ}

open Chowla.Levels Chowla.MarkedGraph
open Chowla.Lift (Edges)
variable {D : Scene} {q r : ℝ} {ι : Type*}
  {E : Edges ι} {z : ι → ℕ} {f : ι → Word} {T : ι → Nil G}

open FH
open Chowla.Ladder (R)
variable {a b B C α β γ τ κ c : ℝ} {j m : ℕ}

theorem Obstruction.degree {l n : ℕ} (h : Obstruction D G z T l p) (hln : l ≤ n) :
    Obstruction D G z T n p := by
  obtain ⟨χ,hχ,hhor,hb,W,hw,ha⟩ := h
  refine ⟨χ,hχ,hhor,hb,W,hw,?_⟩
  intro i hi
  obtain ⟨P,m,hm,hm',he⟩ := ha i hi
  let Q : ℕ → ℤ := fun j => if j ≤ l then P j else 0
  refine ⟨Q,m,hm,hm',?_⟩
  have hQ (t : ℝ) : rightEval n Q t = rightEval l P t := by
    unfold rightEval coeffEval
    rw [←sum_subset (range_mono (Nat.succ_le_succ hln)) (by
      intro i _ hi
      have hi' : ¬ i ≤ l := fun h => hi (mem_range.mpr (Nat.lt_succ_of_le h))
      simp [Q,hi'])]
    exact sum_congr rfl fun i hi => by simp [Q,Nat.le_of_lt_succ (mem_range.mp hi)]
  simpa only [hQ] using he

theorem LinearLinks.mono (h : LinearLinks D G z T E p)
    (hh : 0 < D.h) (hQ : 0 < D.Q) (hpq : p ≤ q) :
    LinearLinks D G z T E q := by
  intro i j v w he
  obtain ⟨b,h₁,h₂,h₃,h₄,K,g,hS,ha,hb,φ,hφ,hf,hi⟩ := h he
  have hn : 0 < width D.h D.Q := by unfold width; positivity
  exact ⟨b,h₁,h₂,h₃,h₄,K,g,hS.mono _ hn hpq,ha,hb,φ,hφ,
    fun i j => (hf i j).trans hpq,fun i j => (hi i j).trans hpq⟩

/-- Comparison needed only in fixed dimension, away from the diagonal,
for noncommutative models with one-dimensional center. -/
def PairRate (s d : ℕ) (c : ℝ) : Prop :=
  ∀ {G : Geometry s d} {p Q : ℝ} {h u v N l k : ℕ} {A B : Nil G} {f g : Word},
    OrderedLayers G → (¬ ∀ x y : G.L, ⁅x,y⁆ = 0) →
    Native G h p u f A → Native G h p v g B → CenterMode G A → CenterMode G B →
    1 ≤ p → 0 < Q → Q ≤ k → Q ≤ l → k ≠ l → u ≠ v →
    exp (c*p) ≤ width h Q →
    1/(exp p)^16 * width h Q ≤ ‖overlap N f g l k‖ →
    Compared G h u v l k A B (width h Q) (c*p)

theorem PairRate.compare (h : PairRate s d c) [Fintype ι]
    (ho : OrderedLayers G) (hc : ¬ ∀ x y : G.L, ⁅x,y⁆ = 0)
    (hn : ∀ i, Native G D.h p (z i) (f i) (T i)) (hv : ∀ i, CenterMode G (T i))
    (hp : 1 ≤ p) (hw : exp (c*p) ≤ width D.h D.Q) (hz : Function.Injective z)
    (hg : Graph E z f D.U D.X D.h D.Q (1/(exp p)^16)) :
    EdgeComparison D G z T E (c*p) := by
  intro i j v w he
  obtain ⟨hl,hr⟩ := hg.positions.labels he
  exact h ho hc (hn i) (hn j) (hv i) (hv j) hp hg.positions.qpos
    (hg.positions.band _ hr).1 (hg.positions.band _ hl).1 (hg.off he).2.symm
    (hz.ne (hg.off he).1) hw (hg.large he)

end LastBlock

end
end AffineElliott
end
