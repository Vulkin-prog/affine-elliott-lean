module

public import AffineElliott.CommonTerminal

/-! # Maximal marked sums with growing test complexity and period -/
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
open OAI.Erdos3
open scoped TensorProduct
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff
open Chowla.MarkedGraph

def admissible (s m h : ℕ) (p : ℝ) (u : ℕ) (f : Word) :=
  f = 0 ∨ Varies s m h p u f

theorem properties {f : Word} (hf : admissible s m h p u f) :
    Supported u h f ∧ UnitTest f := by
  rcases hf with rfl|⟨d,_,G,T,ht⟩
  · exact ⟨fun _ h => False.elim (h rfl),fun _ => by simp⟩
  obtain ⟨l,r,k,hl,_,hr,_,_,ψ,_,hψ,he⟩ := ht.data
  constructor
  · intro n hn
    by_cases h' : n ∈ Ico l r
    · exact ⟨hl.trans (mem_Ico.mp h').1,(mem_Ico.mp h').2.trans_le hr⟩
    exact False.elim (hn (by rw [he,ite_eq_right h']))
  · intro n
    rw [he]
    split
    · rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (hψ n)).trans
      exact (T.norm_eval_le _).trans (by exact_mod_cast ht.norm)
    · simp

def options (D : Scene) (s m : ℕ) (p : ℝ) (u : ℕ) :=
  {x | ∃ f, admissible s m D.h p u f ∧ D.sizeAt u f = x}

def maximum (D : Scene) (s m : ℕ) (p : ℝ) (u : ℕ) :=
  sSup (options D s m p u)

theorem choice_bound (D : Scene) (s m : ℕ) (p : ℝ) (u : ℕ) :
    ∀ x ∈ options D s m p u, x ≤ D.massAt u := by
  rintro _ ⟨f,hf,rfl⟩
  let _ : Signal := D.sig
  exact norm_score (f:=fun _ => f) (x:=u) (properties hf).2

theorem le_maximum {f : Word} (hf : admissible s m D.h p u f) :
    D.sizeAt u f ≤ maximum D s m p u :=
  le_csSup ⟨_,choice_bound D s m p u⟩ ⟨f,hf,rfl⟩

theorem maximum_nonneg (D : Scene) (s m : ℕ) (p : ℝ) (u : ℕ) :
    0 ≤ maximum D s m p u :=
  (D.size_nonneg _ 0).trans (le_maximum (Or.inl rfl))

/-- The maximal score for any family of tests, adjoining the zero word. -/
def peak (D : Scene) (F : ℕ → Word → Prop) (u : ℕ) :=
  sSup {x | ∃ f, (f = 0 ∨ F u f) ∧ D.sizeAt u f = x}

theorem sum_peak (D : Scene) (F : ℕ → Word → Prop) (A : Finset ℕ) {M : ℝ}
    (h : ∀ f : ℕ → Word, (∀ u ∈ A, f u = 0 ∨ F u (f u)) →
      ∑ u ∈ A, D.sizeAt u (f u) ≤ M) :
    ∑ u ∈ A, peak D F u ≤ M := by
  induction A using Finset.induction_on generalizing M with
  | empty => simpa using h 0 (by simp)
  | @insert i A hi ih =>
    rw [sum_insert hi,← le_sub_iff_add_le]
    refine csSup_le ⟨_,0,Or.inl rfl,rfl⟩ ?_
    rintro x ⟨g,hg,rfl⟩
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    apply ih
    intro f hf
    have hz := h (Function.update f i g) (by
      intro v hv
      rcases mem_insert.mp hv with rfl|h'
      · simpa using hg
      · simpa only [Function.update_of_ne (show v ≠ i from by rintro rfl; exact hi h')]
          using hf v h')
    rw [sum_insert hi,Function.update_self] at hz
    rw [le_sub_iff_add_le,add_comm]
    exact le_trans (le_of_eq (congrArg (_ + ·) (sum_congr rfl fun v hv => by
      rw [Function.update_of_ne (show v ≠ i from by rintro rfl; exact hi hv)]))) hz

theorem sum_maximum (D : Scene) (s m : ℕ) (p : ℝ) (A : Finset ℕ) {M : ℝ}
    (h : ∀ f : ℕ → Word, (∀ u ∈ A, admissible s m D.h p u (f u)) →
      ∑ u ∈ A, D.sizeAt u (f u) ≤ M) :
    ∑ u ∈ A, maximum D s m p u ≤ M :=
  sum_peak D (Varies s m D.h p) A h

theorem maximal_sum (hGRH : DirichletLNonvanishingRightOfHalf) (ha : 0 < a)
    (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C) (j s m : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j, ∑ u ∈ Ico D.X (2*D.X),
      maximum D s m (log (rate D.x k)) u ≤ (1/(rate D.x k)^2)*D.X*D.h := by
  filter_upwards [window,negligible_mass ha hb hB hC j hk,
    exclude_varying (descent hGRH ha hb hB hC j) s m hk] with D hw hm he
  apply sum_maximum
  intro f hf
  by_contra! hl
  apply he
  have hh := hw.1.h_pos
  have hv := many (D:=D) (M:=admissible s m D.h (log (rate D.x k)))
    hh (rate_ge_one hw.1.scale k) hm (fun u hu => ⟨hf u hu,properties (hf u hu)⟩) hl.le
  exact hv.map fun _ _ h h' => h'.resolve_left (h.ne_zero hh)

end LastBlock

end
end AffineElliott
end
