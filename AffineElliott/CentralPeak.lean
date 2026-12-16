module

public import AffineElliott.AdaptedFamily

/-! # Finite reduction to a one-dimensional center with a nonzero character -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Direct Chowla.Terminal Chowla.Vertical Chowla.LocalLift
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open scoped TensorProduct BigOperators NNReal
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff
variable {s d r : ℕ} {G : Geometry s d} {D : Scene} {p q : ℝ}

open FH
open Chowla.Levels (Word)
variable {m : ℕ}

def CentralTest (G : Geometry s d) (h : ℕ) (p : ℝ) (u : ℕ) (f : Word) : Prop :=
  ∃ t : Nil G, Native G h p u f t ∧ CenterMode G t

def CentralPeak (D : Scene) (s m : ℕ) (p : ℝ) : Prop :=
  ∃ d ≤ m, ∃ G : Geometry s d, OrderedLayers G ∧
    (¬ ∀ x y : G.L, ⁅x,y⁆ = 0) ∧ finrank ℚ (LieAlgebra.center ℚ G.L) = 1 ∧
    D.Many (exp p) (CentralTest G D.h p)

theorem CentralPeak.mono (h : CentralPeak D s m p) (hpq : p ≤ q) :
    CentralPeak D s m q := by
  obtain ⟨d,hd,G,ho,hc,hr,hm⟩ := h
  refine ⟨d,hd,G,ho,hc,hr,(hm.mono (exp_le_exp.mpr hpq)).map ?_⟩
  rintro u f _ ⟨t,ht,hmode⟩
  exact ⟨t,ht.mono hpq,hmode⟩

def levelLoss (s d : ℕ) := verticalLoss s d * (splitLoss d * adaptedLoss d)

theorem levelLoss_one (s d : ℕ) : 1 ≤ levelLoss s d :=
  one_le_mul_of_one_le_of_one_le (verticalLoss_one s d)
    (one_le_mul_of_one_le_of_one_le (splitLoss_one d) (adaptedLoss_one d))

def totalLoss (s : ℕ) : ℕ → ℝ
  | 0 => 1
  | i+1 => totalLoss s i * levelLoss s i

theorem totalLoss_one (s d : ℕ) : 1 ≤ totalLoss s d := by
  induction d with
  | zero => exact le_rfl
  | succ i ih => exact one_le_mul_of_one_le_of_one_le ih (levelLoss_one s i)

theorem totalLoss_mono (s : ℕ) : Monotone (totalLoss s) :=
  monotone_nat_of_le_succ fun i =>
    le_mul_of_one_le_right (zero_le_one.trans (totalLoss_one s i)) (levelLoss_one s i)

/-- The cost is a product over dimensions. There is no extra growth
with p even if the quotient is required at every dimension. -/
theorem central_induction (hh : 0 < D.h) (hy : 0 < D.Y)
    (hd : d ≤ m) (h : D.Many (exp p) (NativeTest G D.h p))
    (hp : 3 ≤ p) (hq : totalLoss s (d+1) * p ≤ q) :
    D.Many (exp q) (CommutativeClass s m D.h q) ∨ CentralPeak D s m q := by
  induction d using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    let a := adaptedLoss d*p
    let b := splitLoss d*a
    let c := verticalLoss s d*b
    have hp' : 0 ≤ p := by linarith
    have hpa : p ≤ a := le_mul_of_one_le_left hp' (adaptedLoss_one d)
    have hab : a ≤ b := le_mul_of_one_le_left (hp'.trans hpa) (splitLoss_one d)
    have hbc : b ≤ c := le_mul_of_one_le_left (hp'.trans (hpa.trans hab)) (verticalLoss_one s d)
    have hlow := hp.trans (hpa.trans (hab.trans hbc))
    have hc : totalLoss s d * c ≤ q := by
      simpa only [totalLoss,c,b,a,levelLoss,mul_assoc] using hq
    have hcq : c ≤ q := le_trans (le_mul_of_one_le_left (by linarith : 0 ≤ c)
      (totalLoss_one s d)) hc
    obtain ⟨E,ho,he⟩ := adapted_family hy h (by linarith) (le_refl a)
    by_cases hcomm : ∀ x y : E.L, ⁅x,y⁆ = 0
    · refine Or.inl ((many_mono he (hab.trans (hbc.trans hcq))).map ?_)
      exact fun _ _ _ hf => ⟨d,hd,E,hcomm,hf⟩
    have he' := Adapted.geometry_of_many hy he
    have hd' : 0 < d := by
      by_contra! h'
      exact hcomm (low_geometry (Or.inr (by omega)) E)
    rcases fixed_split hh hy he (hp.trans hpa) he' hd' (le_refl b) with
      ⟨v,hv,hz,hg,hm⟩|⟨hr,hm⟩
    · obtain ⟨n,hn,F,hF⟩ := central_drop (G:=E) v hv hz (by linarith)
        (GeometryComplexityLE.mono E.model he' hab) hg (le_refl c)
      exact ih n hn (G:=F) (hn.le.trans hd) (hF D hm) hlow
        ((mul_le_mul_of_nonneg_right (totalLoss_mono s hn) (by linarith : 0 ≤ c)).trans hc)
    · exact Or.inr (CentralPeak.mono ⟨d,hd,E,ho,hcomm,hr,hm⟩ (hbc.trans hcq))

theorem central_reduction (hh : 0 < D.h) (hy : 0 < D.Y)
    (h : CommonPeak D s m p) (hp : 3 ≤ p) (hq : totalLoss s (m+1) * p ≤ q) :
    D.Many (exp q) (CommutativeClass s m D.h q) ∨ CentralPeak D s m q := by
  obtain ⟨d,hd,G,hm⟩ := h
  exact central_induction hh hy hd hm hp ((mul_le_mul_of_nonneg_right
    (totalLoss_mono s (Nat.succ_le_succ hd)) (by linarith : 0 ≤ p)).trans hq)

end LastBlock

end
end AffineElliott
end
