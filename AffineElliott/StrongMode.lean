module

public import AffineElliott.PowerModes

/-! # Selection of a single mode before comparing geometries -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla
open Chowla.Terminal
open Chowla.Direct (Geometry)
open Chowla.MarkedGraph (Supported UnitTest)
open Chowla.Levels (Word)
open Chowla.Vertical
open OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
open OAI.Erdos3
open scoped TensorProduct
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff
variable {s d m r : ℕ} {G : Geometry s d} {D : Scene} {p q : ℝ}
variable {u h : ℕ} {f : Word} {K T U : ℝ}

/-- The chosen component may vary between blocks. -/
theorem strong_mode (hd : d ≤ m) (hr : r ≤ d) (hp : 4 ≤ exp p)
    (v : Fin r → G.L) (hz : ∀ i (w : G.L), ⁅v i,w⁆ = 0)
    (hv : ∀ i a, rationalLogHeight (G.model.basis.repr (v i) a) ≤ p)
    (hd' : 0 < D.h) (hl : D.Large (exp p^3) u f)
    (hf : NativeTest G D.h p u f)
    (hu : 2*exp p^3*exp p^modeDegree m ≤ U) :
    ∃ (k : Fin r → ℤ) (g : Word) (t : Nil G),
      (∀ i, |(k i:ℝ)| ≤ exp p ^ capDegree m) ∧ Native G D.h (p+1) u g t ∧
      Mode G v k t ∧ D.Large U u g := by
  obtain ⟨t,ht⟩ := hf
  obtain ⟨J,inst,k,hcard,hk,hops⟩ := uniform_modes hd hr hp ht.complexity.1 v hz hv
  let T := exp p^3
  obtain ⟨V,hV,herr⟩ := hops t ht.complexity ht.norm
  obtain ⟨a,b,m,ha,hab,hb,hm₀,hmp,ψ,hψ,hψ',hf⟩ := ht.data
  let g (j : J) (n : ℕ) : ℂ := if n ∈ Ico a b then ψ n * (V j).eval (fun _ => n) else 0
  have hnorm (j : J) (n : ℕ) : ‖ψ n * (V j).eval (fun _ => n)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψ' n)).trans (((V j).norm_eval_le _).trans
      (by simpa using NNReal.coe_le_coe.mpr (hV j).2.1))
  have hs (j : J) : Supported u D.h (g j) := by
    intro n hn
    have h₁ : n ∈ Ico a b := by by_contra h₁; exact hn (ite_eq_right h₁)
    exact ⟨ha.trans (mem_Ico.mp h₁).1,(mem_Ico.mp h₁).2.trans_le hb⟩
  have hunit (j : J) : UnitTest (g j) := by
    intro n
    simp only [g]
    split
    · exact hnorm _ _
    · simp
  have he (n : ℕ) : ‖(∑ j, g j n) - f n‖ ≤ 1/(2*T)/2 := by
    by_cases hn : n ∈ Ico a b
    · simp only [g,hf n,ite_eq_left hn,← mul_sum, ← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hψ' n)).trans (herr _)
    · simp only [g,hf n,ite_eq_right hn, sum_const_zero, sub_zero, norm_zero]
      positivity
  obtain ⟨j,hj⟩ := large_component hd' (one_le_pow₀ (by linarith : 1 ≤ exp p))
    (by positivity) hcard hu hl g he hs hunit
  exact ⟨k j,g j,V j,hk j,⟨(hV j).1,(hV j).2.1,a,b,m,ha,hab,hb,hm₀,
    hmp.trans (exp_le_exp.mpr (by linarith)),ψ,hψ,hψ',fun _ => rfl⟩,(hV j).2.2,hj⟩

theorem mode_phase {k : Fin d → ℤ} {t : Nil G}
    (hcomm : ∀ x y : G.L, ⁅x,y⁆ = 0)
    (ht : Native G h p u f t) (hm : Mode G G.model.basis k t) (hK : exp p ≤ K) :
    PolynomialClass s h K u f := by
  obtain ⟨P,hP,he⟩ := abelian_mode hcomm k hm
  obtain ⟨l,r,m,hl,hr,ht',hpos,hb,ψ,hper,hunit,hf⟩ := ht.data
  let z := t.observable (QuotientGroup.mk (1:G.model.RealGroup))
  have hz : ‖z‖ ≤ 1 := (t.norm_le _).trans (by exact_mod_cast ht.norm)
  refine ⟨P,hP,l,r,m,hl,hr,ht',hpos,hb.trans hK,fun n => ψ n * z,?_,?_,?_⟩
  · intro n
    exact congrArg (fun w => w*z) (hper n)
  · intro n
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans (hunit n)
  · intro n
    simp only [hf n,he,Int.cast_natCast,z,mul_assoc]

def CommutativeClass (s m h : ℕ) (p : ℝ) (u : ℕ) (f : Word) :=
  ∃ d ≤ m, ∃ G : Geometry s d, (∀ x y : G.L, ⁅x,y⁆ = 0) ∧ NativeTest G h p u f

theorem commute_valid (s m h : ℕ) (p : ℝ) : Valid h (CommutativeClass s m h p) := by
  rintro u f ⟨d,hd,G,_,hf⟩
  exact properties (s:=s) (m:=m) (p:=p) (Or.inr ⟨d,hd,G,hf⟩)

theorem commute_large (hp : 4 ≤ exp p) (hh : 0 < D.h)
    (hl : D.Large (exp p^3) u f) (hf : CommutativeClass s m D.h p u f)
    (hu : 2*exp p^3*exp p^modeDegree m ≤ U) (hK : exp (p+1) ≤ K) :
    ∃ g, PolynomialClass s D.h K u g ∧ D.Large U u g := by
  obtain ⟨d,hd,G,hc,hg⟩ := hf
  have hp' : 0 ≤ p := by
    rw [← one_le_exp_iff]
    linarith
  have hv (i j : Fin d) : rationalLogHeight (G.model.basis.repr (G.model.basis i) j) ≤ p := by
    rw [Module.Basis.repr_self_apply]
    split <;> simpa [rationalLogHeight] using hp'
  obtain ⟨_,g,t,_,ht,hm,hg'⟩ := strong_mode hd le_rfl hp G.model.basis
    (fun i => hc (G.model.basis i)) hv hh hl hg hu
  exact ⟨g,mode_phase hc ht hm hK,hg'⟩

end LastBlock

end
end AffineElliott
end
