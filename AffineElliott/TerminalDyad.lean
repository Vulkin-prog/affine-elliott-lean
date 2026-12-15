module

public import AffineElliott.TerminalMaximum
public import AffineElliott.TerminalRanges

/-! # The sliding terminal supremum on a real dyad -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla
open Chowla.Terminal
open Chowla.Ladder (R)
open Chowla.Levels (Word)
open Chowla.Direct (Geometry Grid NativeWord)
open ErdosGRH
variable {a b B C : ℝ} {j s d k m u h : ℕ} {p q : ℝ} {D : Scene}
variable {X Z : ℕ → ℝ} {σ : ℕ → Signal} {E : ℝ}

/-- The exact half-open dyad and normalization, including nonintegral bases. -/
def maximal (D : Scene) (s m : ℕ) (p : ℝ) :=
  (∑ u ∈ Ico ⌈D.x⌉₊ ⌈2*D.x⌉₊, maximum D s m p u) / (D.x*D.h)

theorem normalized (w : D.Window a b B C) {T : ℝ} (ht : 2 ≤ T)
    (hm : (∑ u ∈ Ico D.X (2*D.X), maximum D s m p u) ≤ (1/T^2)*D.X*D.h) :
    maximal D s m p ≤ 1/T := by
  have hx := w.large
  have hx' : 0 < D.x := by linarith
  have hh := w.h_pos
  have hc : (D.X : ℝ) ≤ 2*D.x := by
    unfold Scene.X
    linarith [Nat.ceil_lt_add_one hx'.le]
  have hl : ⌈2*D.x⌉₊ ≤ 2*D.X := by
    apply Nat.ceil_le.mpr
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
  unfold maximal
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_trans (sum_le_sum_of_subset_of_nonneg
    (Ico_subset_Ico (le_refl D.X) hl) (fun u _ _ => maximum_nonneg _ _ _ _ _))
  have ht' : 0 < T := by linarith
  apply hm.trans
  field_simp
  nlinarith

/-- The terminal estimate for any fixed rate index. The nilmanifold, test,
periodic weight and interval can all be chosen separately at each start. -/
theorem terminal_dyad (hGRH : DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s m : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
      maximal ⟨σ i,Z i,P,Q,h,S,j⟩ s m (log (rate (Z i) k)) ≤ 1/rate (Z i) k := by
  have hu := maximal_sum hGRH (half_pos ha) hb (by linarith : b ≤ 2*B) hC j s m hk
  filter_upwards [to_window hs.1 hn ha hb hB C,
    (tendsto_arrays (hn.control hs)).eventually (along_iff.mp hu),
    ((rate_atTop k (by omega)).comp (hn.large hs.1)).eventually_ge_atTop 2] with i hw he hr
  intro P Q h S w
  exact normalized (D:=⟨σ i,Z i,P,Q,h,S,j⟩) (a:=a/2) (b:=b) (B:=2*B) (C:=C)
    (hw P Q h S w) hr (he P Q h S (hw P Q h S w))

open OAI.Erdos3
open scoped TensorProduct
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff
open Chowla.Levels.Band

/-- Direct specialization of the supremum to a given subinterval, with
the two weights and the ordering of the factors written out. -/
theorem one_test {G : Geometry s d} {T : Nil G} {l r t : ℕ}
    (hd : d ≤ m) (ht : T.ComplexityLE p) (ht' : T.normBound ≤ 1)
    (hl : u ≤ l) (hlr : l ≤ r) (hr : r ≤ u+D.h) (ht₀ : 0 < t) (ht₁ : (t:ℝ) ≤ exp p)
    {ψ : Word} (hψ : Function.Periodic ψ t) (hu : ∀ n, ‖ψ n‖ ≤ 1) :
    ‖∑ n ∈ Ico l r, @signalAt D.sig n * ν D.S D.j n * mark (Law.primes D.Q) n *
        ψ n * T.eval (fun _ => n)‖ ≤ maximum D s m p u := by
  let f : Word := fun n => if n ∈ Ico l r then ψ n * T.eval (fun _ => n) else 0
  have h : admissible s m D.h p u f := Or.inr
    ⟨d,hd,G,T,ht,ht',l,r,t,hl,hlr,hr,ht₀,ht₁,ψ,hψ,hu,fun _ => rfl⟩
  apply le_trans (le_of_eq _) (le_maximum h)
  unfold Scene.sizeAt MarkedGraph.score
  congr 1
  rw [← sum_subset (Ico_subset_Ico hl hr)
    (f := fun n => @F D.sig D.S (mark D.U) D.j n * f n)
    (fun n _ hn => by simp only [f,ite_eq_right hn,mul_zero])]
  refine sum_congr rfl fun n hn => ?_
  simp only [F,Scene.U,f,ite_eq_left hn]
  ring

end LastBlock

end
end AffineElliott
end
