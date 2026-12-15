module

public import AffineElliott.SharpHeights
public import AffineElliott.LocalHeights
public import AffineElliott.PolyCut
public import AffineElliott.RefinedBlocks

/-! # Large polynomial correlations on every short block -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k d m u H : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X K C : ℝ}

def pureSites (X : ℝ) (t : Fin k → ℝ) (j : Fin k) : GeneralSite :=
  ⟨X,arch (t j),arch (t j),(arch_phase _).1.disk,(arch_phase _).1.2.1⟩

def pureRow (a : Fin k → ℕ) (b : Fin k → ℤ) (X : ℝ) (t : Fin k → ℝ) :=
  markedRow a b (pureSites X t) (fun _ => 1)

theorem pure_admissible (hx : 0 < X) (t : Fin k → ℝ) (j : Fin k) :
    (pureSites X t j).admissible X 1 := by
  rw [GeneralSite.admissible,rpow_one,exp_log hx]
  exact ⟨le_rfl,le_rfl⟩

theorem pure_phase (ha : Forms a b) (hx : (formSize a b:ℝ) ≤ X)
    (t : Fin k → ℝ) {n : ℕ} (hn : n ∈ closedDyad X) :
    pureRow a b X t n = phaseRow (fun _ => 1) (logPhase a b t) n := by
  have h (j : Fin k) := (mem_Ioc.mp (lin_in_scale ha hx
    (closedDyad_inScale ((Nat.cast_nonneg _).trans hx)) n hn j)).1
  unfold pureRow markedRow siteRow phaseRow
  rw [logWave_integer t h]
  refine congrArg (fun z : ℂ => 1*z) (prod_congr rfl fun j _ => ?_)
  simp only [GeneralSite.value,pureSites,unmarked (arch_phase _).1.disk,positivePart,
    ite_eq_right (h j).ne']

theorem large_from_ball {f : ℕ → ℂ} {z : ℂ} (hz : ‖z‖ = 1)
    (h : ∀ j < m, ‖f (u+j)-z‖ ≤ 1/2) :
    (m:ℝ)/2 ≤ ‖∑ n ∈ Ico u (u+m), f n‖ := by
  have e := (norm_sub_norm_le (∑ _j ∈ range m, z) (∑ j ∈ range m, f (u+j)))
  rw [← sum_sub_distrib] at e
  have h' := e.trans (norm_sum_le_of_le _ (n:=fun _ => (1:ℝ)/2)
    (fun j hj => by rw [norm_sub_rev]; exact h j (mem_range.mp hj)))
  rw [sum_const,card_range,nsmul_eq_mul,norm_mul,Complex.norm_natCast,hz,sum_const,card_range,nsmul_eq_mul] at h'
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  linarith

/-- A uniform lower bound for the polynomial test, including H = 1. -/
theorem pure_block (ha : Forms a b) (hx : (formSize a b:ℝ) ≤ X)
    (hr : 2*shiftRadius (beta a b) ≤ X) {t : Fin k → ℝ} (hm : 0 < m)
    (hi : Ico u (u+m) ⊆ closedDyad X)
    (hb : localFrequency (beta a b) t X m (d+1) ≤ K)
    (hc : slopeCost (beta a b) d * K ≤ 1/2) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧
      (m:ℝ)/2 ≤ ‖∑ n ∈ Ico u (u+m), polyTwist (pureRow a b X t) p n‖ := by
  have hu := block_left ((Nat.cast_nonneg _).trans hx) hm hi
  obtain ⟨p,hp,hL⟩ := log_remainder ha hr hu hb
  let F := unitTwist (logUnit a b t u m) (rescalePoly u m p)
  have e : ‖F 0‖ = 1 := by
    simp [F,unitTwist,logUnit,unitPhase,wave_norm,turn_norm]
  refine ⟨p,hp,large_from_ball e ?_⟩
  intro j hj
  have hj' : u+j ∈ closedDyad X := hi (mem_Ico.mpr ⟨by omega, by omega⟩)
  have hv : (j:ℝ)/m ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast hj.le) (by positivity)⟩
  have eq : polyTwist (pureRow a b X t) p (u+j) = F (j/(m:ℝ)) := by
    rw [polyTwist,pure_phase ha hx _ hj',← polyTwist,log_grid _ _ _ _ _ _ hj,one_mul]
    rfl
  rw [eq]
  apply (hL _ hv 0 ⟨le_rfl,zero_le_one⟩).trans
  rw [sub_zero,abs_of_nonneg hv.1]
  exact (mul_le_mul_of_nonneg_right hc hv.1).trans
    (mul_le_of_le_one_right (by norm_num) hv.2)

theorem cover_dyad (hx : 4 ≤ X) (hh : 0 < H) (hH : H ≤ dyadSize X)
    (hC : 0 ≤ C) {x : ℕ} (h : x ∈ closedDyad X) :
    ∃ u, AdmissibleBlock (closedDyad X) H C x u H := by
  rw [closedDyad_eq hx,mem_Ico] at h
  let u := min x (⌈X⌉₊ + dyadSize X - H)
  refine ⟨u,hh,le_rfl,?_,x,mem_Ico.mpr ?_,?_⟩
  · rw [closedDyad_eq hx]
    intro n hn
    rw [mem_Ico] at hn ⊢
    dsimp [u] at *
    omega
  · dsimp [u]
    omega
  rw [sub_self,abs_zero]
  positivity

theorem local_lower (hx : 4 ≤ X) (hh : 0 < H) (hH : H ≤ dyadSize X)
    (hC : 0 ≤ C) {F : ℕ → ℕ → ℝ}
    (hle : ∀ u m, Ico u (u+m) ⊆ closedDyad X → F u m ≤ 1)
    (hge : ∀ u, Ico u (u+H) ⊆ closedDyad X → 1/6 ≤ F u H) :
    X/12 ≤ maxTotal X H C F := by
  have h₁ : X/12 ≤ ∑ _x ∈ closedDyad X, (1:ℝ)/6 := by
    rw [sum_const,nsmul_eq_mul]
    change X/12 ≤ dyadSize X * ((1:ℝ)/6)
    linarith [dyadSize_lower hx]
  refine h₁.trans (sum_le_sum fun x hx' => ?_)
  obtain ⟨u,hu⟩ := cover_dyad hx hh hH hC hx'
  exact (hge u hu.2.2.1).trans (localSup_ge zero_le_one (fun a m h => hle a m h.2.2.1) hu)

end
end AffineElliott
end
