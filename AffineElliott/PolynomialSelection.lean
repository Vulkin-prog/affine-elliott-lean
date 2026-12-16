module

public import AffineElliott.BoundedModel
public import AffineElliott.CommonTerminal

/-! # Polynomial cost for selecting a common geometry in Lemma 10.2 -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Terminal
open Chowla.Levels (Word)
open Chowla.Direct (Geometry)
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

/-- At fixed dimension and degree bounds, one keeps a fraction at
least exp(-Cp) of the separated blocks, with the same values on the
retained blocks. The new log complexity is at most Cp. -/
theorem polynomial_selection {D : Scene} {s m : ℕ} {p q T U : ℝ}
    (hy : 0 < D.Y) (hp : 1 ≤ p) (hq : modelCost s m * p ≤ q)
    (ht : T ≤ U) (hu : T * exp q ≤ U) (hh : D.Many T (Varies s m D.h p)) :
    ∃ d ≤ m, ∃ G : Geometry s d, D.Many U (NativeTest G D.h q) := by
  have hpq : p ≤ q := (le_mul_of_one_le_left (zero_le_one.trans hp)
    (by linarith only [modelCost_min s m] : 1 ≤ modelCost s m)).trans hq
  obtain ⟨V,hV,hsize,hv⟩ := hh.data
  have hne : V.Nonempty := by
    by_contra! he
    rw [he,card_empty,Nat.cast_zero,mul_zero] at hsize
    exact hy.not_ge hsize
  let _ : Nonempty V := hne.to_subtype
  have hi (v : V) : ∃ (f : Word) (d : ℕ) (G : Geometry s d) (A : Nil G),
      d ≤ m ∧ Native G D.h p v f A ∧ D.Large T v f := by
    obtain ⟨f,⟨d,hd,G,A,hA⟩,hl⟩ := hv v v.property
    exact ⟨f,d,G,A,hd,hA,hl⟩
  choose f d G A hd hA hl using hi
  obtain ⟨v,_,E,_,W,S,_,_,hW,hS⟩ :=
    bounded_common_model.{0,0,0} s m (G:=↥V) (σ:=Unit) (L:=fun i => (G i).L) (d:=d) hd (fun i => (G i).model)
      (w:=fun _ => 1) A univ univ_nonempty hp (fun i => (hA i).complexity)
  let F : Geometry s (d v) := { L := (G v).L, model := E }
  let B := W.map (Function.Embedding.subtype (fun x => x ∈ V))
  have hb : B ⊆ V := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact y.property
  refine ⟨d v,hd v,F,hh.one.trans ht,B,Scene.Blocks_subset hV hb,?_,?_⟩
  · rw [card_univ,Fintype.card_coe] at hW
    have he : (V.card:ℝ) ≤ exp q * W.card := by
      rw [Real.exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hW
      exact hW.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hq) (Nat.cast_nonneg _))
    unfold B
    rw [card_map]
    exact hsize.trans ((mul_le_mul_of_nonneg_left he (zero_le_one.trans hh.one)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)))
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    obtain ⟨hs,hn,he,_⟩ := hS y hy
    exact ⟨f y,native_transfer (G:=G y) (T:=A y) (E:=F) (S:=S y) (hA y) (hs.mono hq) hn he hpq,(hl y).mono ht⟩

end LastBlock

end
end AffineElliott
end
