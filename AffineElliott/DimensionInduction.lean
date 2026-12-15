module

public import AffineElliott.FixedDescent

/-! # Dimension induction for one fixed-prime array on growing prefixes -/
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

open Levels MarkedGraph
variable {D : ℕ → Scene} {r : ℝ}

theorem PrefixData.many (h : PrefixData D) {i : ℕ} {P : ℕ → Word → Prop}
    (hr : 0 ≤ r) {f : Word} (hf : P 1 f) (hl : (D i).Large (exp r) 1 f) :
    (D i).Many (exp r) P := by
  have he := one_le_exp_iff.mpr hr
  have hh : (1:ℝ) ≤ (D i).h := by exact_mod_cast h.pos i
  refine ⟨he,{1},?_,?_,?_⟩
  · constructor
    · rintro ⟨u,hu⟩
      simp only [mem_singleton] at hu
      simp [hu,h.start]
    intro u v hne
    have hu := mem_singleton.mp u.property
    have hv := mem_singleton.mp v.property
    exact (hne (Subtype.ext (hu.trans hv.symm))).elim
  · rw [Scene.Y,MarkedGraph.height,position,h.start,card_singleton,Nat.cast_one,mul_one]
    exact (div_le_self zero_le_one (by linarith)).trans he
  · rintro u hu
    rw [mem_singleton] at hu
    subst u
    exact ⟨f,hf,hl⟩

theorem dim_zero_simple {G : Geometry s 0} {u h : ℕ} {f : Word} {T : Nil G}
    (hf : Native G h r u f T) : SimpleTest r f := by
  have h0 (x y : G.model.RealGroup) : x = y := by
    apply NilpotentLieBCHGroup.ext
    apply (G.model.basis.baseChange ℝ).repr.injective
    exact Finsupp.ext (fun i => Fin.elim0 i)
  have he (n : ℕ) : T.eval (fun _ => (n:ℤ)) = T.eval (fun _ => 0) := by
    exact congrArg (fun z : G.model.RealGroup => T.observable (QuotientGroup.mk z)) (h0 _ _)
  obtain ⟨l,v,m,_,_,_,hm,hm',w,hw,hb,hf'⟩ := hf.data
  let z := T.eval (fun _ => 0)
  have hz : ‖z‖ ≤ 1 := (T.norm_eval_le _).trans (by exact_mod_cast hf.norm)
  refine ⟨l,v,m,fun n => w n * z,hm,hm',fun n => by simp only [hw n],
    fun n => ?_,fun n => ?_⟩
  · rw [norm_mul]
    exact disk_weight_mul (hb n) (norm_nonneg _) hz
  · rw [hf',he]

def Excluded (D : ℕ → Scene) (G : Geometry s d) : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∀ᶠ i in atTop, ¬ (D i).Many (exp r) (NativeTest G (D i).h r)

def Lower (D : ℕ → Scene) (d : ℕ) : Prop :=
  ∀ n < d, ∀ s, 1 ≤ s → ∀ G : Geometry s n, Excluded D G

theorem Lower.no_approx (h : PrefixData D) (ih : Lower D d) (hs : 1 ≤ s)
    (hr : 1 ≤ r) (hg : G.model.GeometryComplexityLE r) : NoApprox D G r := by
  intro χ hn hc C
  obtain ⟨B,hB⟩ := (Set.finite_range fun j => rationalLogHeight (χ (G.model.basis j))).bddAbove
  let p := max (max r C) B
  have hp : r ≤ p := (le_max_left ..).trans (le_max_left ..)
  have hp₀ : 0 ≤ p := zero_le_one.trans (hr.trans hp)
  have hb (i) : rationalLogHeight (χ (G.model.basis i)) ≤ p :=
    (hB (Set.mem_range_self i)).trans (le_max_right ..)
  have he : C ≤ exp p :=
    ((le_max_right ..).trans (le_max_left ..) : C ≤ p).trans (by linarith [add_one_le_exp p])
  obtain ⟨a,ha⟩ := Horizontal.pull_bound.{0} s
  let q := max 1 (Horizontal.cost a (s+s) p)
  obtain ⟨n,hn',E,hE⟩ := horizontal_drop G χ hc hn hb
    (GeometryComplexityLE.mono _ hg hp) hp₀ (A:=s) (a:=a) (q:=q) (le_max_right ..)
    (ha G.model p hp₀)
  have hs' : 1 ≤ Horizontal.step s s := by
    unfold Horizontal.step
    exact Nat.mul_pos hs (Nat.succ_pos _)
  filter_upwards [ih n hn' _ hs' E q (le_max_left ..)] with i h' f T hf hl hA
  apply h' (hE _ _)
  exact h.many hp₀ ⟨T,hf.mono hp,hA.mono he⟩ (hl.mono (exp_le_exp.mpr hp))

theorem Lower.no_invariant (ih : Lower D d) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hg : G.model.GeometryComplexityLE r) :
    ∀ᶠ i in atTop, ¬∃ v : G.L, v ≠ 0 ∧ (∀ w : G.L, ⁅v,w⁆ = 0) ∧
      (∀ j, rationalLogHeight (G.model.basis.repr v j) ≤ r) ∧
      (D i).Many (exp r) (fun u f => ∃ t : Nil G,
        Native G (D i).h r u f t ∧ Chowla.Vertical.Invariant G v t) := by
  let q := max 1 (Chowla.Vertical.dropCost s r)
  let V := {v : G.L | ∀ j, rationalLogHeight (G.model.basis.repr v j) ≤ r}
  have hV : V.Finite := finite_height G.model.basis r
  have hu : ∀ᶠ i in atTop, ∀ v ∈ V, v ≠ 0 → (∀ w : G.L, ⁅v,w⁆ = 0) →
      ¬(D i).Many (exp r) (fun u f => ∃ t : Nil G,
        Native G (D i).h r u f t ∧ Chowla.Vertical.Invariant G v t) := by
    refine (eventually_all_finite hV).mpr fun v hv => ?_
    by_cases hx : v ≠ 0 ∧ ∀ w : G.L, ⁅v,w⁆ = 0
    · obtain ⟨n,hn,E,hE⟩ := vertical_drop (G:=G) v hx.1 hx.2 (zero_le_one.trans hr) hg hv
        (q:=q) (le_max_right ..)
      exact (ih n hn _ hs E q (le_max_left ..)).mono fun i hi _ _ hm => hi (hE _ hm)
    exact Eventually.of_forall fun i h₁ h₂ => (hx ⟨h₁,h₂⟩).elim
  filter_upwards [hu] with i he
  rintro ⟨v,hv,hz,hb,hm⟩
  exact he v hb hv hz hm

theorem Lower.adapted (h : PrefixData D) (ih : Lower D d) (hs : 1 ≤ s)
    (hd : 0 < d) (ha : Admissible G) (hr : 1 ≤ r) (hg : G.model.GeometryComplexityLE r) :
    ∀ᶠ i in atTop, ¬(D i).Many (exp r) (NativeTest G (D i).h r) := by
  let q := max r ((Chowla.Vertical.frequencyCost ((r+4)^14)+4)^4)
  have hq : 1 ≤ q := hr.trans (le_max_left ..)
  have hG := GeometryComplexityLE.mono G.model hg (show r ≤ q from le_max_left ..)
  filter_upwards [ih.no_invariant hs hq hG,
    no_vertical h ha hs (ih.no_approx h hs hq hG)] with i hi hv hm
  rcases center_split (h.pos i) (h.height i) hm hr hg hd (q:=q) (le_max_right ..) with
    h' | ⟨_,h'⟩
  · exact hi h'
  exact hv h'

theorem PrefixData.excluded (h : PrefixData D) (s : ℕ) (hs : 1 ≤ s) (G : Geometry s d) :
    Excluded D G := by
  induction d using Nat.strong_induction_on generalizing s with
  | ind d ih =>
    intro r hr
    by_cases hg : G.model.GeometryComplexityLE r
    · rcases d.eq_zero_or_pos with rfl | hd
      · filter_upwards [h.simple r] with i hi hm
        obtain ⟨f,⟨T,hf⟩,hl⟩ := h.obtain_one hm
        exact hi f hl (dim_zero_simple hf)
      have ih' : Lower D d := ih
      obtain ⟨A⟩ := Adapted.exists_control G.model (zero_le_one.trans hr) hg
      let E := Adapted.rebased G A
      let q := (r+12)^12
      have hq : r ≤ q := (show r ≤ r+12 by linarith).trans
        (le_self_pow₀ (by linarith : 1 ≤ r+12) (by decide))
      have hE : Admissible E := ⟨A.weight,A.model_layers⟩
      have hc : E.model.GeometryComplexityLE q := GeometryComplexityLE.mono _
        A.geometry (by linarith [Adapted.enlarged_budget (zero_le_one.trans hr)])
      filter_upwards [ih'.adapted h hs hd hE (hr.trans hq) hc] with i hi hm
      apply hi
      refine hm.transfer (exp_le_exp.mpr hq) ?_
      rintro u f hl ⟨t,ht⟩
      exact ⟨f,⟨A.rebase t,Adapted.native A ht⟩,hl.mono (exp_le_exp.mpr hq)⟩
    exact Eventually.of_forall fun i hm => hg (Adapted.geometry_of_many (h.height i) hm)

end FH

end
end AffineElliott
end
