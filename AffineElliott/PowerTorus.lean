module

public import AffineElliott.SmallGeometry

/-! # Power savings for varying commutative geometries of bounded dimension -/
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
open ErdosGRH
open Chowla.Ladder (R)
variable {X Z : ℕ → ℝ} {σ : ℕ → Signal}
variable {a b B C E β η τ : ℝ} {j : ℕ}

theorem loss_modes {x : ℝ} (hr' : 1 ≤ R x) (hp : 1 ≤ η*R x) (hT : 4 ≤ power x η)
    (hτ : ((modeDegree m:ℝ)+4)*η ≤ τ) :
    (power x η)^3 ≤ (power x τ)^3 ∧
      2*(power x η)^3*(power x η)^modeDegree m ≤ (power x τ)^3 ∧
      exp (η*R x+1) ≤ (power x τ)^16 := by
  have hr := zero_le_one.trans hr'
  have hs := mul_le_mul_of_nonneg_right hτ hr
  have ht := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (modeDegree m)) (by linarith : 0 ≤ η*R x)
  have h₀ : 1 ≤ power x τ := one_le_exp_iff.mpr (by linarith)
  have h₁ : power x η ≤ power x τ := exp_le_exp.mpr (by linarith)
  have h₂ : (power x η)^(modeDegree m+4) ≤ power x τ := by
    unfold power
    rw [← exp_natCast_mul,exp_le_exp]
    push_cast
    linarith
  refine ⟨pow_le_pow_left₀ (power_pos ..).le h₁ 3,?_,?_⟩
  · apply le_trans _ (h₂.trans (le_self_pow₀ h₀ (by decide : 3 ≠ 0)))
    rw [pow_add,mul_comm _ ((power x η)^modeDegree m),pow_succ' (power x η) 3]
    have hu := power_pos x η
    gcongr
    linarith
  · apply le_trans _ (le_self_pow₀ h₀ (by decide : 16 ≠ 0))
    exact exp_le_exp.mpr (by linarith)

theorem exclude_torus (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (hβ : 0 < β) (j s m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ charge 0*η ≤ a ∧ ∀ᶠ D in scenes a b B C j,
      Sharp D (2*((s+1+2:ℕ):ℝ)) ((D.P:ℝ)^β) →
      ¬ D.Many ((power D.x η)^3) (CommutativeClass s m D.h (η*R D.x)) := by
  obtain ⟨τ,hτ,hc,he⟩ := exclude_phase hGRH ha hb hB hC hβ j s
  let η := τ / ((modeDegree m:ℝ)+4)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ τ := div_le_self hτ.le (by linarith [Nat.cast_nonneg (α:=ℝ) (modeDegree m)])
  have hu : ((modeDegree m:ℝ)+4)*η ≤ τ := by
    unfold η
    rw [mul_div_cancel₀ _ (by positivity)]
  refine ⟨η,hη,(mul_le_mul_of_nonneg_left hη' (charge_pos _).le).trans hc,?_⟩
  filter_upwards [he,window,((power_large hη).comp large_x).eventually_ge_atTop 4,
    (rad_tendsto.const_mul_atTop hη).eventually_ge_atTop 1] with D hn hw hT hp
  intro har hmany
  obtain ⟨h₁,h₂,h₃⟩ := loss_modes hw.1.scale hp hT hu
  apply hn har
  apply hmany.transfer h₁
  intro u f hl hf
  obtain ⟨g,⟨F,hF⟩,hg⟩ := commute_large hT hw.1.h_pos hl hf h₂ h₃
  exact ⟨g,⟨F,hF.degree.trans (Nat.le_succ _),hF.data⟩,hg⟩

theorem torus_mean (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (hβ : 0 < β) (j s m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ D in scenes a b B C j,
      Sharp D (2*((s+1+2:ℕ):ℝ)) ((D.P:ℝ)^β) →
      average D (CommutativeClass s m D.h (log ((D.P:ℝ)^η))) ≤ 1/(D.P:ℝ)^η := by
  obtain ⟨η,hη,hc,he⟩ := exclude_torus hGRH ha hb hB hC hβ j s m
  refine ⟨η/2,by positivity,?_⟩
  filter_upwards [he,power_mass ha hb hB hC j hη hc,window,
    ((power_large hη).comp large_x).eventually_ge_atTop 4] with D hn hm hw ht
  intro h
  have hp : (0:ℝ) < D.P := by exact_mod_cast (show 0 < D.P by have := hw.1.posP; omega)
  have hP := period_le_power hw.1 hη
  have h₁ := peak_bound hw.1 (commute_valid s m D.h (η*R D.x)) ht hm (hn h)
  refine (average_mono (zero_le_one.trans hw.1.large.le)
    (commute_valid s m D.h (η*R D.x)) ?_).trans
    (h₁.trans (one_div_le_one_div_of_le (by positivity) hP))
  rintro u f ⟨d,hd,G,hc,t,ht⟩
  exact ⟨d,hd,G,hc,t,ht.mono ((log_le_iff_le_exp (by positivity)).mpr hP)⟩

/-- Geometry and dimension may change at every starting point.
The only structural restriction here is commutativity. -/
theorem terminal_commutative (hGRH : DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C) (j s m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
      average ⟨σ i,Z i,P,Q,h,S,j⟩ (CommutativeClass s m h (log ((P:ℝ)^η))) ≤ 1/(P:ℝ)^η := by
  obtain ⟨β,hβ,h⟩ := archimedean_power hGRH hs
  obtain ⟨η,hη,he⟩ := torus_mean hGRH (half_pos ha) hb (by linarith : b ≤ 2*B) hC hβ j s m
  refine ⟨η,hη,?_⟩
  filter_upwards [h hn ha hb hB hC (by positivity : 0 ≤ 2*((s+1+2:ℕ):ℝ)) j,
    to_window hs.1 hn ha hb hB C,(tendsto_arrays (hn.control hs)).eventually
      (along_iff.mp he)] with i hi hw hp
  intro P Q H S w
  exact hp P Q H S (hw P Q H S w) (hi P Q H S w)

/-- The complete test family of the terminal estimate at low step or
in dimension at most two, with the power of P in the original statement. -/
theorem terminal_small (hGRH : DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s m : ℕ) (hl : s ≤ 1 ∨ m ≤ 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
      maximal ⟨σ i,Z i,P,Q,h,S,j⟩ s m (log ((P:ℝ)^η)) ≤ 1/(P:ℝ)^η := by
  obtain ⟨η,hη,he⟩ := terminal_commutative hGRH hs hn ha hb hB hC j s m
  refine ⟨η,hη,?_⟩
  filter_upwards [he,hn] with i hh hi
  intro P Q h S hw
  let D : Scene := ⟨σ i,Z i,P,Q,h,S,j⟩
  let p := log ((P:ℝ)^η)
  change average D (Varies s m h p) ≤ _
  refine (average_mono (D:=D) (zero_le_one.trans hi.1.le) (commute_valid s m h p) ?_).trans
    (hh P Q h S hw)
  rintro u f ⟨d,hd,G,hG⟩
  exact ⟨d,hd,G,low_geometry (by omega) G,hG⟩

end LastBlock

end
end AffineElliott
end
