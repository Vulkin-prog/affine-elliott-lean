module

public import AffineElliott.PrefixTests
public import Chowla.Horizontal.Descent
public import Chowla.Vertical.Drop
public import Chowla.Adapted.Many

/-! # Fixing the lower-dimensional model before selecting a scale -/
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

/- Adapted from Chowla.Horizontal.Descent, Chowla.Vertical.Drop
and Chowla.Vertical.Dichotomy by Vlado Vojdanovski. See NOTICE.
The geometry of each descendant is now chosen before the outer scale.
Nonzero modes retain their full central character. -/
open Module Levels
variable {p q : ℝ}

open Chowla.Horizontal
variable {a A : ℕ}

theorem horizontal_drop (G : Geometry s d) (χ : G.L →ₗ[ℚ] ℚ)
    (hc : Subdirect.Horizontal χ) (hn : χ ≠ 0)
    (hb : ∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ p)
    (hD : G.model.GeometryComplexityLE p) (hp : 0 ≤ p) (hq : cost a (s+A) p ≤ q)
    (hL : G.model.GeometryComplexityLE p → PullBound G.model p a) :
    ∃ d' : ℕ, d' < d ∧ ∃ G' : Geometry (step s A) d',
      ∀ D : Scene, D.Many (exp p) (fun u f => ∃ T : Nil G, Native G D.h p u f T ∧
        Approx χ T A u D.h (exp p)) → D.Many (exp q) (NativeTest G' D.h q) := by
  obtain ⟨U,k,hU,hk,hk',hu,hg⟩ := pivot G.model.basis hn hp hb
  obtain ⟨E,hl,hE,he⟩ := model G.model hc hp hD hb hU hu
  have hdim := kernel_lt G.model hc hn
  have hcommon : Common G.model p hc E := ⟨hdim,hl,hE,he⟩
  let : FiniteDimensional ℚ (kernel hc) := E.basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (kernel hc))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (kernel hc)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (kernel hc)) := realification_moduleTopology_t2 E.basis
  have hpq : p ≤ q := (price hp hq (M := 0) (by rw [Nat.cast_zero]; exact (exp_pos _).le)).1
  refine ⟨_,hdim,lowerGeometry (G := G) E A,fun D h => h.transfer (exp_le_exp.mpr hpq) ?_⟩
  rintro u f hlarge ⟨T,hf,ha⟩
  exact one hcommon hp hq (hL hD) hU hk hk' hu hg hf hlarge ha

open Vertical LocalLift

theorem center_quotient_lt (v : G.L) (hv : v ≠ 0) (hz : ∀ w : G.L, ⁅v,w⁆ = 0)
    {n : ℕ} (E : RationalFilteredNilmanifold (G.L ⧸ centralIdeal v hz) s n) : n < d := by
  let I := centralIdeal v hz
  have : Module.Finite ℚ G.L := Module.Finite.of_basis G.model.basis
  have hi : 0 < finrank ℚ I.toSubmodule := by
    rw [Nat.pos_iff_ne_zero,Ne,Submodule.finrank_eq_zero]
    intro he
    have hm : v ∈ I.toSubmodule := central_mem v hz
    rw [he] at hm
    exact hv (by simpa using hm)
  have hq : finrank ℚ (G.L ⧸ I) + finrank ℚ I.toSubmodule = finrank ℚ G.L :=
    I.toSubmodule.finrank_quotient_add_finrank
  have h₁ : finrank ℚ G.L = d := by rw [finrank_eq_card_basis G.model.basis,Fintype.card_fin]
  have h₂ : finrank ℚ (G.L ⧸ I) = n := by rw [finrank_eq_card_basis E.basis,Fintype.card_fin]
  omega

/-- A single rational kernel line suffices to descend every retained test.
The block cutoffs, multipliers and words are unchanged. -/
theorem vertical_drop (v : G.L) (hv : v ≠ 0) (hz : ∀ w : G.L, ⁅v,w⁆ = 0)
    (hp : 0 ≤ p) (hG : G.model.GeometryComplexityLE p)
    (hb : ∀ i, rationalLogHeight (G.model.basis.repr v i) ≤ p)
    (hcost : dropCost s p ≤ q) :
    ∃ n < d, ∃ E : Geometry s n,
      ∀ D : Scene, D.Many (exp p) (fun u f => ∃ t : Nil G, Native G D.h p u f t ∧ Invariant G v t) →
      D.Many (exp q) (NativeTest E D.h q) := by
  classical
  let I := centralIdeal v hz
  obtain ⟨n,_,B,hF,hΓ,hB,he⟩ := quotient_model G.model v I rfl hp hG hb
  let : FiniteDimensional ℚ (G.L ⧸ I) := B.basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (G.L ⧸ I))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (G.L ⧸ I)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (G.L ⧸ I)) := realification_moduleTopology_t2 B.basis
  let E : Geometry s n := { L := G.L ⧸ I, model := B }
  have hq := (dropCost_ge s hp).trans hcost
  have hpq := (quotientHeight_ge hp).trans hq
  refine ⟨n,center_quotient_lt (G:=G) v hv hz B,E,?_⟩
  intro D h
  apply (h.mono (exp_le_exp.mpr hpq)).map
  rintro u f _ ⟨t,ht,hi⟩
  have hI : G.model.filtration.layer (s+1) ≤ I.toSubmodule :=
    by rw [G.model.filtration.terminal]; exact bot_le
  obtain ⟨U,_,hu,hU,_,heval,_⟩ := (Classical.choose_spec (exists_idealInvariant_niltest_budget.{0,0} s)).2
    G.model I hI B hF hΓ t (quotientHeight p) (hp.trans (quotientHeight_ge hp))
    (ht.complexity.mono (quotientHeight_ge hp)) hB (fun i j => he j i) hi
  obtain ⟨l,r,m,hl,hr,hu',hm,hmb,ψ,hψ,hψ',hf⟩ := ht.data
  refine ⟨U,hU.mono hcost,hu.le.trans ht.norm,l,r,m,hl,hr,hu',hm,
    hmb.trans (exp_le_exp.mpr hpq),ψ,hψ,hψ',fun n => ?_⟩
  change f n = if n ∈ Ico l r then ψ n * U.eval (fun _ => n) else 0
  rw [heval,hf]

theorem center_split {D : Scene} (hd : 0 < D.h) (hy : 0 < D.Y)
    (h : D.Many (exp p) (NativeTest G D.h p)) (hp : 1 ≤ p)
    (hG : G.model.GeometryComplexityLE p) (hdim : 0 < d)
    (hq : (frequencyCost ((p+4)^14) + 4)^4 ≤ q) :
    (∃ v : G.L, v ≠ 0 ∧ (∀ w : G.L, ⁅v,w⁆ = 0) ∧
      (∀ i, rationalLogHeight (G.model.basis.repr v i) ≤ q) ∧
      D.Many (exp q) (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Invariant G v t)) ∨
    (finrank ℚ (LieAlgebra.center ℚ G.L) = 1 ∧
      D.Many (exp q) (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ CenterMode G t)) := by
  classical
  let a := (p+4)^14
  let b := frequencyCost a
  have hpa : p ≤ a := by
    have hp' : 1 ≤ p+4 := by linarith
    exact (show p ≤ p+4 by linarith).trans (le_self_pow₀ hp' (by decide))
  have ha := hp.trans hpa
  have ha₀ := zero_le_one.trans ha
  have hmb : modeCost a ≤ b := (le_add_of_nonneg_right ha₀).trans
    (le_add_of_nonneg_right (sq_nonneg a))
  have hab := (modeCost_ge ha₀).trans hmb
  have hb := ha.trans hab
  have hbq : b ≤ q := (show b ≤ b+4 by linarith).trans
    ((le_self_pow₀ (by linarith : 1 ≤ b+4) (by decide : 4 ≠ (0:ℕ))).trans hq)
  have hGa := GeometryComplexityLE.mono G.model hG hpa
  obtain ⟨r,v,hr,hc,hv,hs,hl⟩ := Terminal.Center.basis G.model hp hG
  have hr₀ : 0 < r := by
    by_contra! h0
    have h0' : r = 0 := by omega
    subst r
    let i : Fin d := ⟨0,hdim⟩
    have hne := G.model.basis.ne_zero i
    obtain ⟨z,hz,_,hz'⟩ := LocalLift.central_in_kernel G.model.filtration
      (0 : G.L →ₗ⁅ℚ⁆ G.L) ⟨G.model.basis i,hne,rfl⟩
    have hmem := hs z hz'
    rw [Set.range_eq_empty v,Submodule.span_empty] at hmem
    exact hz hmem
  obtain ⟨k,hk,hm⟩ := many_modes hd hy (many_mono h hpa) ha hGa hr v hc hv hmb
  have hchoose (z : G.L) (hz : z ≠ 0) (hz' : ∀ w : G.L, ⁅z,w⁆ = 0)
      (hheight : ∀ i, rationalLogHeight (G.model.basis.repr z i) ≤ q)
      (hi : ∀ t : Nil G, Mode G v k t → Invariant G z t) :
      z ≠ 0 ∧ (∀ w : G.L, ⁅z,w⁆ = 0) ∧
        (∀ i, rationalLogHeight (G.model.basis.repr z i) ≤ q) ∧
        D.Many (exp q) (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Invariant G z t) := by
    refine ⟨hz,hz',hheight,(hm.mono (exp_le_exp.mpr hbq)).map ?_⟩
    rintro u f _ ⟨t,ht,ht'⟩
    exact ⟨t,ht.mono hbq,hi t ht'⟩
  by_cases hr' : 2 ≤ r
  · let m i := Central.period G.model (v i)
    have hmb' (i : Fin r) : (m i:ℝ) ≤ exp b := by
      refine (Central.period_bound G.model (v i) hGa (hv i)).trans (exp_le_exp.mpr ?_)
      have h₁ : 0 ≤ modeCost a := ha₀.trans (modeCost_ge ha₀)
      have h₂ := mul_le_mul_of_nonneg_right hGa.1 ha₀
      exact add_le_add (le_add_of_nonneg_left h₁) (h₂.trans_eq (sq a).symm)
    obtain ⟨z,hz,hc',hh,c,he,hz'⟩ := Terminal.Center.line G.model.basis hb hr' v hc
      (fun i j => (hv i j).trans hab) hl k hk m
      (fun i => Central.period_pos G.model (v i)) hmb'
    exact Or.inl ⟨z,hchoose z hz hc' (fun i => (hh i).trans hq)
      (fun _ ht => ht.invariant_combination hc he hz')⟩
  let i : Fin r := ⟨0,hr₀⟩
  by_cases hk₀ : k i = 0
  · exact Or.inl ⟨v i,hchoose _ (hl.ne_zero i) (hc i)
      (fun j => (hv i j).trans (hab.trans hbq)) (fun _ ht => ht.invariant_of_zero hk₀)⟩
  refine Or.inr ⟨(center_rank (G:=G) v hc hs hl).trans (by omega),
    (hm.mono (exp_le_exp.mpr hbq)).map ?_⟩
  rintro u f _ ⟨t,ht,ht'⟩
  exact ⟨t,ht.mono hbq,(center_rank (G:=G) v hc hs hl).trans (by omega),
    v i,hl.ne_zero i,hc i,k i,hk₀,ht' i⟩

end FH

end
end AffineElliott
end
