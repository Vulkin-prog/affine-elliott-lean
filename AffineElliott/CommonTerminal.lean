module

public import AffineElliott.TerminalMass
public import OAI.Combinatorics.Progressions.Nilpotent.CommonVariableDimensionNiltests

/-! # Retaining a common geometry at a quantitative density -/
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
open OAI.Erdos3
open scoped TensorProduct
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

def Varies (s m h : ℕ) (p : ℝ) (u : ℕ) (f : Word) :=
  ∃ d ≤ m, ∃ G : Geometry s d, NativeTest G h p u f

theorem native_transfer {G : Geometry s d} {E : Geometry s m} {T : Nil G} {S : Nil E} {f : Word}
    (ht : Native G h p u f T) (hs : S.ComplexityLE q) (hn : S.normBound = T.normBound)
    (he : ∀ x, S.eval x = T.eval x) (hp : p ≤ q) : NativeTest E h q u f := by
  obtain ⟨l,r,b,hl,hr,hh,hb,hb',ψ,hψ,hψ',hf⟩ := ht.data
  exact ⟨S,hs,hn.trans_le ht.norm,l,r,b,hl,hr,hh,hb,hb'.trans (exp_le_exp.mpr hp),
    ψ,hψ,hψ',fun n => by rw [he]; exact hf n⟩

theorem common_geometry (s : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ {D : Scene} {m : ℕ} {p q T U : ℝ},
      0 < D.Y → 0 ≤ p → p ≤ q → (p+N)^N ≤ q → T ≤ U → T * exp q ≤ U →
      D.Many T (Varies s m D.h p) →
      ∃ d ≤ m, ∃ G : Geometry s d, D.Many U (NativeTest G D.h q) := by
  obtain ⟨N,hN,hc⟩ :=
    RationalFilteredNilmanifold.exists_common_variable_dimension_niltest_model.{0,0,0} s
  refine ⟨N,hN,?_⟩
  intro D m p q T U hy hp hpq hq ht hu hh
  obtain ⟨V,hV,hsize,hv⟩ := hh.data
  have hne : V.Nonempty := by
    by_contra! he
    rw [he,card_empty,Nat.cast_zero,mul_zero] at hsize
    exact hy.not_ge hsize
  let _ : Nonempty V := hne.to_subtype
  have hi (v : V) : ∃ (f : Word) (d : ℕ) (G : Geometry s d) (A : Nil G),
      d ≤ m ∧ Native G D.h p v f A ∧ D.Large T v f := by
    obtain ⟨f,⟨d,hd,G,A,hA⟩,hl⟩ := hv v v.property
    exact ⟨f,d,G,A,hd,hA,hl⟩
  choose f d G A hd hA hl using hi
  obtain ⟨v,_,E,_,W,S,_,_,hW,hS⟩ :=
    hc (G:=↥V) (σ:=Unit) (L:=fun i => (G i).L) (d:=d) (fun i => (G i).model)
      (w:=fun _ => 1) A univ univ_nonempty hp (fun i => (hA i).complexity)
  let F : Geometry s (d v) := { L := (G v).L, model := E }
  let B := W.map (Function.Embedding.subtype (fun x => x ∈ V))
  have hb : B ⊆ V := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact y.property
  refine ⟨d v,hd v,F,hh.one.trans ht,B,Scene.Blocks_subset hV hb,?_,?_⟩
  · rw [card_univ,Fintype.card_coe] at hW
    have he : (V.card:ℝ) ≤ exp q * W.card := by
      rw [Real.exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hW
      exact hW.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hq) (Nat.cast_nonneg _))
    unfold B
    rw [card_map]
    exact hsize.trans ((mul_le_mul_of_nonneg_left he (zero_le_one.trans hh.one)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)))
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    obtain ⟨hs,hn,he,_⟩ := hS y hy
    exact ⟨f y,native_transfer (G:=G y) (T:=A y) (E:=F) (S:=S y) (hA y) (hs.mono hq) hn he hpq,(hl y).mono ht⟩

theorem varies_mono {f : Word} (hf : Varies s m h p u f) (hp : p ≤ q) :
    Varies s m h q u f := by
  obtain ⟨d,hd,G,T,hT⟩ := hf
  exact ⟨d,hd,G,T,hT.mono hp⟩

theorem model_budget {x : ℝ} (hr : 4 ≤ log (R x)) (hk : 1 ≤ k) (hm : k ≤ m)
    (hR : 1 ≤ R x) :
    4 * (rate x k)^2 * rate x m ≤ rate x (m+1) := by
  have hl := rate_mono (by linarith : 1 ≤ log (R x)) hm
  have hu : 4 ≤ rate x m := by
    apply (show 4 ≤ R x by linarith [log_le_self (zero_le_one.trans hR)]).trans
    rw [← rate_one (zero_lt_one.trans_le hR)]
    exact rate_mono (by linarith) (hk.trans hm)
  calc
    _ ≤ rate x m * (rate x m)^2 * rate x m := by gcongr; exact (rate_pos ..).le
    _ = (rate x m)^4 := by ring
    _ ≤ _ := rate_nat_pow (by simpa using hr) (by linarith) _

/-- Variable dimension and geometry in every block. The final descent
itself remains uniform over every single common geometry. -/
theorem exclude_varying (hd : Descent (scenes a b B C j)) (s m : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j, ¬ D.Many (4*(rate D.x k)^2)
      (Varies s m D.h (log (rate D.x k))) := by
  obtain ⟨N,hN,hg⟩ := common_geometry s
  let l := (k+1)*N
  have hkl : k ≤ l := by unfold l; nlinarith
  have he : ∀ᶠ D in scenes a b B C j, ∀ d ∈ Iic m,
      ∀ G : Geometry s d, ¬ Bad D G (l+1) :=
    (eventually_all_finset _).mpr (fun d _ => hd.exclude s d _ (by omega))
  filter_upwards [window,large_x.eventually (rate_comp k N),
    log_rad_tendsto.eventually_ge_atTop 4,he] with D hw hc hr hn
  intro hb
  have hR := hw.1.scale
  have hrl : 1 ≤ log (R D.x) := by linarith
  have h₀ := log_nonneg (rate_ge_one hR k)
  have h₁ := Real.log_le_log (rate_pos ..) (rate_mono hrl hkl)
  have h₂ := model_budget hr hk hkl hR
  have h₃ : 4*(rate D.x k)^2 ≤ rate D.x (l+1) :=
    (le_mul_of_one_le_right (by positivity) (rate_ge_one hR l)).trans h₂
  obtain ⟨d,hd,G,hG⟩ := hg (Scene.y_pos hw.1) h₀ h₁ hc h₃
    (by rw [exp_log (rate_pos ..)]; exact h₂) hb
  refine hn d (mem_Iic.mpr hd) G (hG.map ?_)
  rintro _ _ _ ⟨T,hT⟩
  exact ⟨T,hT.mono (Real.log_le_log (rate_pos ..) (rate_mono hrl (Nat.le_succ l)))⟩

open Chowla.MarkedGraph

/-- Assemble the geometric induction before specializing the slot count
or choosing any finite list of observables. -/
theorem descent (hGRH : DirichletLNonvanishingRightOfHalf) (ha : 0 < a)
    (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C) (j : ℕ) :
    Descent (scenes a b B C j) := by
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
  exact hp.descent hGRH ha hb hB hC

end LastBlock

end
end AffineElliott
end
