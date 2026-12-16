module

public import AffineElliott.GraphScales

/-! # Dimension induction with changing step and positive exponents -/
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

/-- Only the nonabelian range is relevant. The step may increase on descent. -/
structure GraphInputs (F : Filter Scene) : Prop where
  pairs : ∀ s d : ℕ, 2 ≤ s → 3 ≤ d → ∃ c : ℝ, 16 ≤ c ∧ PairRate s d c
  projection : ∀ s d : ℕ, 2 ≤ s → 3 ≤ d → ProjectionRate F s d

theorem no_central (hb : 1000000 ≤ b) (hf : F ≤ scenes a b B C j)
    (h : GraphInputs (scenes a b B C j)) (s m : ℕ)
    (ih : ∀ n < m, ∀ t, ∃ γ : ℝ, 0 < γ ∧
      ∀ᶠ D in F, ¬ CommonPeak D t n (γ*R D.x)) :
    ∃ α : ℝ, 0 < α ∧ 16*α ≤ 1 ∧ ∀ᶠ D in F, ¬ CentralGraph D s m (α*R D.x) := by
  have hdim (d : ℕ) (hd : d ≤ m) : ∃ α : ℝ, 0 < α ∧
      ∀ᶠ D in F, ¬ CentralData D s d (α*R D.x) := by
    by_cases hsd : 2 ≤ s ∧ 3 ≤ d
    · obtain ⟨c,hc,hp⟩ := h.pairs s d hsd.1 hsd.2
      obtain ⟨γ,hγ,hg⟩ := ih (d-1) (by omega) (Horizontal.step s (2*s))
      obtain ⟨α,hα,hu⟩ := graph_descent_rate hb hsd.1 hc hp
        (h.projection s d hsd.1 hsd.2) hγ
      refine ⟨α,hα,?_⟩
      filter_upwards [hg,hu.filter_mono hf] with D hn hD
      intro ha
      obtain ⟨e,he,k,hk,G,hg⟩ := hD ha
      exact hn ⟨k,by omega,G,hg⟩
    refine ⟨1,one_pos,Eventually.of_forall ?_⟩
    rintro D ⟨G,_,hn,_⟩
    exact hsd ⟨step_two_of_nonabelian (G:=G) hn,three_of_noncommuting (G:=G) hn⟩
  have hall (I : Finset ℕ) (hI : ∀ d ∈ I, d ≤ m) : ∃ α : ℝ, 0 < α ∧ 16*α ≤ 1 ∧
      ∀ᶠ D in F, ∀ d ∈ I, ¬ CentralData D s d (α*R D.x) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨1/16,by norm_num,by norm_num,by simp⟩
    | @insert d I _ hi =>
      obtain ⟨α,hα,hα',ha⟩ := hi (fun d hd => hI d (mem_insert_of_mem hd))
      obtain ⟨β,hβ,hb⟩ := hdim d (hI d (mem_insert_self ..))
      refine ⟨min α β,lt_min hα hβ,by linarith [min_le_left α β],?_⟩
      filter_upwards [ha,hb,window.filter_mono hf] with D ha hb hw
      have hR := zero_le_one.trans hw.1.scale
      intro e he hE
      rcases mem_insert.mp he with rfl|hi
      · exact hb (hE.mono (mul_le_mul_of_nonneg_right (min_le_right ..) hR))
      · exact ha e hi (hE.mono (mul_le_mul_of_nonneg_right (min_le_left ..) hR))
  obtain ⟨α,hα,hα',ha⟩ := hall (range (m+1))
    (fun _ hd => Nat.le_of_lt_succ (mem_range.mp hd))
  refine ⟨α,hα,hα',?_⟩
  filter_upwards [ha] with D hD
  rintro ⟨d,hd,h⟩
  exact hD d (mem_range.mpr (Nat.lt_succ_of_le hd)) h

theorem graph_induction (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (hf : F ≤ scenes a b B C j) (hβ : 0 < β)
    (hsharp : ∀ s : ℕ, ∀ᶠ D in F, Sharp D (2*((s+1+2:ℕ):ℝ)) ((D.P:ℝ)^β))
    (h : GraphInputs (scenes a b B C j)) (m s : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ D in F, ¬ CommonPeak D s m (γ*R D.x) := by
  induction m using Nat.strong_induction_on generalizing s with
  | ind m ih =>
    obtain ⟨α,hα,hα',hno⟩ := no_central hb hf h s m ih
    obtain ⟨γ,hγ,hr⟩ := require_graph hGRH ha hb hB hC j s m hβ hα hα'
    refine ⟨γ,hγ,?_⟩
    filter_upwards [hr.filter_mono hf,hsharp s,hno] with D hr hs hn
    exact fun h => hn (hr hs h)

end LastBlock

end
end AffineElliott
end
