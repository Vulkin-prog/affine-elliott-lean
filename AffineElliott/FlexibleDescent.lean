module

public import AffineElliott.ArrayRows
public import AffineElliott.PowerPeak

/-! # Geometric descent at arbitrary subpower logarithmic scales -/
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
variable {X Z : ℕ → ℝ} {σ : ℕ → Signal} {E β : ℝ}

open Chowla.MarkedGraph

set_option linter.concreteInstances false
variable [Pace] {F : Filter Scene}

/-- Polynomial losses in the new scale stay below the power threshold
in the scalar obstruction theorem. -/
theorem exclude_scalar (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (hβ : 0 < β) (hr : RowSharp F β) (hf : F ≤ scenes a b B C j) (s k : ℕ) :
    ∀ᶠ D in F, ¬ ScalarBlocks D s k := by
  obtain ⟨η,hη,_,he⟩ := exclude_phase hGRH ha hb hB hC hβ j s
  have hx := large_x.mono_left hf
  filter_upwards [he.filter_mono hf,hr s,hx.eventually (boost_lt_exp k hη),
    ((power_large hη).comp hx).eventually_ge_atTop 1] with D hu hh ht hT
  intro h
  have hm (l : ℕ) (hl : l ≠ 0) : boost D.x k ≤ power D.x η ^ l :=
    ht.le.trans (le_self_pow₀ hT hl)
  apply hu hh
  refine Scene.Many.transfer h (hm 3 (by decide)) ?_
  rintro u f hl ⟨P,hP⟩
  exact ⟨f,⟨P,hP.mono (hm 16 (by decide))⟩,hl.mono (hm 3 (by decide))⟩

/-- Descent for every growth function whose fixed powers are eventually
bounded by log log of the terminal base. -/
theorem flexible_descent (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (hβ : 0 < β) (hr : RowSharp F β) (hf : F ≤ scenes a b B C j) :
    Descent F := by
  have hp : Inputs (scenes a b B C j) := {
    detector := native_detector
    vertical := Vertical.reduction
    pair := fun s => by
      obtain ⟨c,hc,h⟩ := StepDrop.criterion.{0} s
      exact Pair.comparison hc h
    scalar := fun d => Lift.Poly.lipschitz.{0} hGRH (d+1) 1
    alignment := Forbidden.aligned
    projection := fun s d _ => PrimeTwist.Spectrum.projection hGRH hb s d
    elimination := fun s d _ => Horizontal.elimination a b B C j s d
  }
  intro s d k _
  obtain ⟨A,hA,hc⟩ := hp.pair s
  obtain ⟨L,hL,hred⟩ := hp.vertical s
  let K := ((k+1)*12+1)*L
  have hK : 1 ≤ K := Nat.mul_pos (Nat.succ_pos _) (by omega)
  obtain ⟨S,M,hv⟩ := hp.vertical_drop (by linarith) s d K A hK (by omega)
  refine ⟨max s S,max K M,hK.trans (le_max_left ..),?_⟩
  filter_upwards [(tempo_tendsto.mono_left hf).eventually_ge_atTop 1,hv.filter_mono hf,
    exclude_scalar hGRH ha hb hB hC hβ hr hf s K,
    (vertical_cases ha hb hB hC j s d A L k hL hred hc (hp.detector s)).filter_mono hf]
    with D hx hv ha' hcases
  intro G hbad
  rcases hcases G hbad with hscalar | hdrop | ⟨G',hgraph⟩
  · exact (ha' hscalar).elim
  · exact hdrop.mono hx (le_max_left ..) (le_max_left ..)
  · exact (hv G' hgraph).mono hx (le_max_right ..) (le_max_right ..)

theorem adapt_budget {x : ℝ} (hr : 4 ≤ tempo x) (hk : 1 ≤ k) (hm : k ≤ m) :
    4 * (boost x k)^2 * boost x m ≤ boost x (m+1) := by
  have hl := boost_mono (by linarith : 1 ≤ tempo x) hm
  have hu : 4 ≤ boost x m := by
    apply le_trans (b:=boost x 1)
    · rw [boost,pow_one]
      linarith [add_one_le_exp (tempo x)]
    exact boost_mono (by linarith) (hk.trans hm)
  calc
    _ ≤ boost x m * (boost x m)^2 * boost x m := by gcongr; exact (boost_pos ..).le
    _ = (boost x m)^4 := by ring
    _ ≤ _ := boost_nat_pow (by simpa using hr) (by linarith) _

/-- Variable dimension and geometry in every block. The final descent
itself remains uniform over every single common geometry. -/
theorem exclude_adapted (hf : F ≤ scenes a b B C j) (hd : Descent F) (s m : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ D in F, ¬ D.Many (4*(boost D.x k)^2)
      (Varies s m D.h (log (boost D.x k))) := by
  obtain ⟨N,hN,hg⟩ := common_geometry s
  let l := (k+1)*N
  have hkl : k ≤ l := by unfold l; nlinarith
  have he : ∀ᶠ D in F, ∀ d ∈ Iic m,
      ∀ G : Geometry s d, ¬ Bad D G (l+1) :=
    (eventually_all_finset _).mpr (fun d _ => hd.exclude s d _ (by omega))
  filter_upwards [window.filter_mono hf,(large_x.mono_left hf).eventually (boost_comp k N),
    (tempo_tendsto.mono_left hf).eventually_ge_atTop 4,he] with D hw hc hr hn
  intro hb
  have hR := hw.1.scale
  have hrl : 1 ≤ tempo D.x := by linarith
  have h₀ := log_nonneg (boost_ge_one hR k)
  have h₁ := Real.log_le_log (boost_pos ..) (boost_mono hrl hkl)
  have h₂ := adapt_budget hr hk hkl
  have h₃ : 4*(boost D.x k)^2 ≤ boost D.x (l+1) :=
    (le_mul_of_one_le_right (by positivity) (boost_ge_one hR l)).trans h₂
  obtain ⟨d,hd,G,hG⟩ := hg (Scene.y_pos hw.1) h₀ h₁ hc h₃
    (by rw [exp_log (boost_pos ..)]; exact h₂) hb
  refine hn d (mem_Iic.mpr hd) G (hG.map ?_)
  rintro _ _ _ ⟨T,hT⟩
  exact ⟨T,hT.mono (Real.log_le_log (boost_pos ..) (boost_mono hrl (Nat.le_succ l)))⟩

end LastBlock

end
end AffineElliott
end
