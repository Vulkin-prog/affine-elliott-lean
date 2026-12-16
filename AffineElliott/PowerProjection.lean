module

public import AffineElliott.ProjectedObstruction

/-! # Power-rate projection and the reduction to a single pair of orbits -/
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
variable {D : Scene} {a b B C α β γ p q : ℝ} {s d j m : ℕ} {F : Filter Scene}

open Chowla.Bipartition

/-- The graph of rational automorphisms forces a common horizontal form
on a power fraction of vertices, with exponent as small as prescribed. -/
theorem power_projection (hGRH : DirichletLNonvanishingRightOfHalf)
    (hb : 1000000 ≤ b) (hs : 2 ≤ s) (d : ℕ) :
    ProjectionRate (scenes a b B C j) s d := by
  intro τ hτ
  have hl : 0 < pullLoss d := (by norm_num : (0:ℝ) < 2).trans_le (le_max_left ..)
  let v := τ/pullLoss d
  have hv : 0 < v := div_pos hτ hl
  obtain ⟨δ,hδ,hg⟩ := all_geometry_rates (a:=a) (B:=B) (C:=C) (j:=j)
    hGRH hb hv d (2*s)
  let α := min δ v
  have hα : 0 < α := lt_min hδ hv
  let κ := α/projectLoss d
  have hκ : 0 < κ := div_pos hα (project_pos d)
  have hq : projectLoss d*κ = α := mul_div_cancel₀ _ (project_pos d).ne'
  have hpay : pullLoss d*v = τ := mul_div_cancel₀ _ hl.ne'
  have h₁ := (rad_tendsto (a:=a) (b:=b) (B:=B) (C:=C) (j:=j)).const_mul_atTop hκ
  have h₂ := (power_large hκ).comp (large_x (a:=a) (b:=b) (B:=B) (C:=C) (j:=j))
  refine ⟨κ,hκ,?_⟩
  filter_upwards [window,hg α hα (min_le_left ..),h₁.eventually_ge_atTop 1,
    h₁.eventually_ge_atTop s,h₁.eventually_ge_atTop d,h₂.eventually_ge_atTop 6,
    h₂.eventually_ge_atTop (Lift.Poly.reverseCost (2*s) 1),
    h₂.eventually_ge_atTop (dilationCost (2*s))] with D hw he h1 h2 h3 h4 h5 h6
  have hu : 0 < D.U.card := Nat.cast_pos.mp ((exp_pos _).trans_le (count_outer hw.1 hb))
  intro G ι _ E z f T hna hgeom hg hl
  refine project_rate_constants hs hw.1.h_pos hu h1 h2 h3 h4 h5 h6 ?_
    (mul_le_mul_of_nonneg_right (min_le_right ..) (zero_le_one.trans hw.1.scale)) ?_
    he T hna hgeom hg hl
  · rw [←mul_assoc,hq]
  · rw [←mul_assoc,hpay]

def FixedPairs : Prop :=
  ∀ s d : ℕ, 2 ≤ s → 3 ≤ d → ∃ c : ℝ, 16 ≤ c ∧ PairRate s d c

theorem inputs_of_pairs (hGRH : DirichletLNonvanishingRightOfHalf)
    (hb : 1000000 ≤ b) (hp : FixedPairs) :
    GraphInputs (scenes a b B C j) :=
  ⟨hp,fun _ d hs _ => power_projection hGRH hb hs d⟩

variable {X Z : ℕ → ℝ} {σ : ℕ → Signal} {E : ℝ}

theorem terminal_power_of_pairs (hGRH : DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s m : ℕ) (hp : FixedPairs) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
      maximal ⟨σ i,Z i,P,Q,h,S,j⟩ s m (log ((P:ℝ)^η)) ≤ 1/(P:ℝ)^η := by
  exact terminal_power_of_inputs hGRH hs hn ha hb hB hC j s m
    (inputs_of_pairs hGRH hb hp)

end LastBlock

end
end AffineElliott
end
