module

public import AffineElliott.PairedForms
public import Chowla.Pair.Comparison
public import Chowla.Vertical.Dichotomy

/-! # A common vertical mode excludes every positive power of the dilation ratio -/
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

open OAI.Erdos3.CircleFourier NilpotentLieBCHGroup Module Chowla.Vertical

/-- Retain the action of the entire central line. Knowing the value of
the character at just one translation would lose the dilation information. -/
def CenterMode (G : Geometry s d) (T : Nil G) : Prop :=
  finrank ℚ (LieAlgebra.center ℚ G.L) = 1 ∧
  ∃ v : G.L, v ≠ 0 ∧ (∀ y : G.L, ⁅v,y⁆ = 0) ∧
    ∃ k : ℤ, k ≠ 0 ∧ ∀ (t : ℝ) y, T.observable (realBCHLine
      (hnil:=G.model.filtration.realification.lowerCentralSeries_eq_bot)
      (Central.direction G.model v) t • y) =
        character (k • (t : Vertical.Angle)) * T.observable y

variable {p q j : ℕ} {K : LieSubalgebra ℚ (Bool → G.L)}

theorem all_twins (hr : finrank ℚ (LieAlgebra.center ℚ G.L) = 1)
    {y : G.L} (hy : y ≠ 0) (hc : y ∈ LieAlgebra.center ℚ G.L)
    (he : twin p q j y ∈ K) {v : G.L} (hv : ∀ w : G.L, ⁅v,w⁆ = 0) :
    twin p q j v ∈ K := by
  let Y : LieAlgebra.center ℚ G.L := ⟨y,hc⟩
  let V : LieAlgebra.center ℚ G.L := ⟨v,fun w => by rw [← lie_skew,hv,neg_zero]⟩
  have hY : Y ≠ 0 := fun h => hy (congrArg Subtype.val h)
  have hV : V ∈ Submodule.span ℚ {Y} := by
    rw [(finrank_eq_one_iff_of_ne_zero Y hY).mp hr]
    trivial
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hV
  have h : a • y = v := congrArg Subtype.val ha
  rw [← h,map_smul]
  exact Submodule.smul_mem K.toSubmodule _ he

def centerMove (G : Geometry s d) (p q j : ℕ) (v : G.L) (t : ℝ) :
    (square G).RealGroup :=
  ⟨t • ((1:ℝ) ⊗ₜ[ℚ] twin p q j ((Central.period G.model v:ℚ) • v))⟩

theorem move_inside {v : G.L} (h : twin p q j v ∈ K) (t : ℝ) :
    (centerMove G p q j v t).coord ∈ realificationLieSubalgebra K := by
  apply Submodule.smul_mem (K.toSubmodule.baseChange ℝ)
  refine Submodule.tmul_mem_baseChange_of_mem 1 ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ h

theorem see_move (p q j : ℕ) (v : G.L) (t : ℝ) (i : Bool) :
    see G i (centerMove G p q j v t) =
    realBCHLine (Central.direction G.model v) ((coeff p q j i:ℝ) * t) := by
  apply NilpotentLieBCHGroup.ext
  change realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i)
    (t • ((1:ℝ) ⊗ₜ[ℚ] twin p q j ((Central.period G.model v:ℚ) • v))) =
    ((coeff p q j i:ℝ)*t) • ((1:ℝ) ⊗ₜ[ℚ] ((Central.period G.model v:ℚ) • v))
  rw [map_smul,realificationLieHom_tmul]
  change t • ((1:ℝ) ⊗ₜ[ℚ] (coeff p q j i • ((Central.period G.model v:ℚ) • v))) = _
  rw [← TensorProduct.smul_tmul,Rat.smul_def,mul_one,TensorProduct.smul_tmul',
    TensorProduct.smul_tmul',smul_eq_mul,smul_eq_mul,mul_one,mul_comm t]

theorem move_commutes (p q j : ℕ) {v : G.L} (hv : ∀ w : G.L, ⁅v,w⁆ = 0)
    (t : ℝ) (x : (square G).RealGroup) : Commute (centerMove G p q j v t) x := by
  apply coordinate_ext G
  intro i
  rw [map_mul,map_mul,see_move]
  exact realBCHLine_commute _ (Central.direction_central G.model v hv) _ _

theorem phase_diff (hpq : p ≠ q) (hj : 0 < j) {k : ℤ} (hk : k ≠ 0) :
    ∃ t : ℝ, character (k • (((coeff p q j false:ℝ)*t:ℝ) : Vertical.Angle)) *
      star (character (k • (((coeff p q j true:ℝ)*t:ℝ) : Vertical.Angle))) = -1 := by
  let a : ℝ := coeff p q j false
  let b : ℝ := coeff p q j true
  have hn : a - b ≠ 0 := by
    apply sub_ne_zero.mpr
    simp only [a,b,coeff,Bool.false_eq_true,ite_false,ite_true,Rat.cast_pow,Rat.cast_natCast]
    exact_mod_cast (show q^j ≠ p^j from fun h => hpq ((Nat.pow_left_injective hj.ne' h).symm))
  let t := (1/2/(k:ℝ))/(a-b)
  have ht : a*t + -(b*t) = 1/2/(k:ℝ) := by
    rw [← sub_eq_add_neg,← sub_mul]
    exact mul_div_cancel₀ _ hn
  refine ⟨t,?_⟩
  rw [← character_neg,← character_add,← smul_neg,← smul_add,← AddCircle.coe_neg,
    ← AddCircle.coe_add,ht,half_turn hk]

theorem incompatible (hpq : p ≠ q) (hT : CenterMode G T)
    (view : Bool → (square G).Space → G.model.Space)
    (hview : ∀ i z x, view i (z • x) = see G i z • view i x)
    (F : (square G).Space → ℂ)
    (hF : ∀ x, F x = T.observable (view false x) * star (T.observable (view true x)))
    (hAvoid : ∀ z : (square G).RealGroup, z.coord ∈ realificationLieSubalgebra K →
      (∀ x, Commute z x) → ∀ c : ℂ, (∀ x, F (z • x) = c * F x) → c = 1) :
    Submodule.span ℚ (paired K p q 0) ≠ ⊤ := by
  rintro h
  obtain ⟨hr,v,hv,hc,k,hk,hm⟩ := hT
  obtain ⟨y,hy,hy',j,hj,he⟩ := last_pair G.model.filtration.lowerCentralSeries_eq_bot hv h
  have h' := all_twins hr hy hy' he hc
  obtain ⟨t,ht⟩ := phase_diff hpq hj hk
  have hh := hAvoid _ (move_inside h' t) (move_commutes p q j hc t) (-1) (fun x => by
    rw [hF,hF,hview,hview,see_move,see_move,hm,hm,star_mul,← ht]
    ring)
  norm_num at hh

end FH

end
end AffineElliott
end
