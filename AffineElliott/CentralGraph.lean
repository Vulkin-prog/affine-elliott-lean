module

public import AffineElliott.CentralPeak
public import AffineElliott.UniversalGraph

/-! # The remaining power problem involves only centered graphs -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Terminal
open Chowla.Ladder (R)
open Chowla.Direct (Geometry)
open Module ErdosGRH
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff
variable {D : Scene} {a b B C α β γ p q : ℝ} {s d j m : ℕ}

def CentralGraph (D : Scene) (s m : ℕ) (p : ℝ) : Prop :=
  ∃ d ≤ m, ∃ G : Geometry s d, OrderedLayers G ∧
    (¬ ∀ x y : G.L, ⁅x,y⁆ = 0) ∧ finrank ℚ (LieAlgebra.center ℚ G.L) = 1 ∧
    D.Graphical ((exp p)^3) (1/(exp p)^16) (CentralTest G D.h p)

theorem commute_enlarge (h : D.Many (exp p) (CommutativeClass s m D.h p))
    (hpq : p ≤ q) (hq : 0 ≤ q) :
    D.Many ((exp q)^3) (CommutativeClass s m D.h q) := by
  refine (h.mono ((exp_le_exp.mpr hpq).trans
    (le_self_pow₀ (Real.one_le_exp hq) (by decide : 3 ≠ (0:ℕ))))).map ?_
  rintro u f _ ⟨d,hd,G,hc,t,ht⟩
  exact ⟨d,hd,G,hc,t,ht.mono hpq⟩

theorem central_graph (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s m : ℕ) (hα : 0 < α) (hα' : 16*α ≤ 1) :
    ∀ᶠ D in scenes a b B C j,
      CentralPeak D s m (α*R D.x) → CentralGraph D s m (α*R D.x) := by
  filter_upwards [universal_graph ha hb hB hC j hα hα',window] with D hg hw
  rintro ⟨d,hd,G,ho,hc,hr,hm⟩
  have hp := mul_nonneg hα.le (zero_le_one.trans hw.1.scale)
  exact ⟨d,hd,G,ho,hc,hr,hg _ (hm.mono
    (le_self_pow₀ (Real.one_le_exp hp) (by decide : 3 ≠ (0:ℕ))))⟩

/-- Once the common twist has a fixed saving, only one-dimensional
centers carrying nonzero characters can obstruct the power estimate. -/
theorem require_graph (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s m : ℕ) (hβ : 0 < β) (hα : 0 < α) (hα' : 16*α ≤ 1) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ D in scenes a b B C j,
      Sharp D (2*((s+1+2:ℕ):ℝ)) ((D.P:ℝ)^β) →
      CommonPeak D s m (γ*R D.x) → CentralGraph D s m (α*R D.x) := by
  obtain ⟨τ,hτ,_,ht⟩ := exclude_torus hGRH ha hb hB hC hβ j s m
  have hc := zero_lt_one.trans_le (totalLoss_one s (m+1))
  let γ := min τ α / totalLoss s (m+1)
  have hγ : 0 < γ := by unfold γ; positivity
  have he : totalLoss s (m+1)*γ = min τ α := mul_div_cancel₀ _ hc.ne'
  refine ⟨γ,hγ,?_⟩
  filter_upwards [ht,central_graph ha hb hB hC j s m hα hα',scene_scale,window,
    (rad_tendsto.const_mul_atTop hγ).eventually_ge_atTop 3] with D hno hg hs hw hp
  intro hsharp hm
  have hR := zero_le_one.trans hw.1.scale
  have hle : totalLoss s (m+1)*(γ*R D.x) ≤ min τ α * R D.x := by rw [←mul_assoc,he]
  rcases central_reduction hw.1.h_pos hs.ypos hm hp hle with hu|hv
  · exact (hno hsharp (commute_enlarge hu
      (mul_le_mul_of_nonneg_right (min_le_left ..) hR) (mul_nonneg hτ.le hR))).elim
  · exact hg (hv.mono (mul_le_mul_of_nonneg_right (min_le_right ..) hR))

end LastBlock

end
end AffineElliott
end
