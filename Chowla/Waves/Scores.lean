/- Modified from Chowla.Waves.Prefix in ordinary-chowla. See NOTICE. -/
module

public import Chowla.Waves.Upper
public import Chowla.Law.Jensen
public import Chowla.Law.Band
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From aligned harmonic tests to ordinary maximal means -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise


open Law

def scores (u : Cut) {D : Type*} [Fintype D] [Nonempty D] (P : ℕ)
    (U : D → ℤ → ℂ) : Obs :=
  waveMax (fun d i => conj (U d (i:Fin P).val)) (markMean P) u.y


variable {D : Type*} [Fintype D] [Nonempty D] {A : Source} {P : ℕ} {U : D → ℤ → ℂ}

theorem scores_realized (u : Cut) (N : ℕ) (hU : ∀ d, U d ∈ A.tests) (x : ℕ) (P : ℕ) :
    ∃ w : Word, plant x P w ∈ A.system.atoms ∧
      ∑ i : Fin P, @weighted (u.sig N) P (x+i.val+1)*conj (w i.val) = (scores u P U N (x+1) : ℂ) := by
  let W : D → Fin P → ℂ := fun d i => conj (U d i.val)
  let a : Fin P → ℝ := waveWord (markMean P) u.y N (x+1)
  let d := waveIndex W a
  let z := waveSum (W d) a
  refine ⟨_, A.plant (hU d) (c := conj (alignPhase z)) (by simp) x P, ?_⟩
  change _ = (‖z‖:ℂ)
  rw [← alignPhase_mul z]
  conv_rhs => arg 2; unfold z waveSum
  rw [Finset.mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  dsimp only [weighted, W, a, waveWord]
  rw [u.at_pos N (by omega : 0 < x + i.val + 1),Complex.ofReal_mul]
  rw [show x + i.val + 1 = x + 1 + i.val by omega, map_mul, starRingEnd_self_apply]
  simp only [markMean]
  ring

theorem scores_bdd (u : Cut) (U : D → ℤ → ℂ) (P : ℕ) :
    Bdd (scores u P U) := by
  exact Bdd.waveMax (reads_markMean P).bdd u.bdd_y (fun d (i:Fin P) => conj (U d i.val))


theorem scores_bound (hU : ∀ d, U d ∈ A.tests) (hP : 0 < P)
    (u : Cut) (b : ℕ) {ε : ℝ} (he : 0 ≤ ε)
    (hb : Across fun N Z => best A.system (@weighted (u.sig N) P) Z P 1 ≤ ε) :
    Law.I u b (scores u P U) ≤ 6*ε*P*b := by
  refine I_of_upper_half _ _ _ (scores_bdd u U P) (by positivity) ?_
  intro a b ha hb'
  have hscale := hb.mul (by norm_num : 0 < (3:ℝ)/2)
  filter_upwards [hscale a b ha hb',Across.of_eventually
    (eventually_ge_atTop (P:ℝ)) a b ha hb'] with N hN ht Y hY hY' X e
  subst Y
  have hX : P ≤ X := by exact_mod_cast ht X hY hY'
  have hz := hN X hY hY'
  rw [div_mul_eq_mul_div] at hz
  choose w hw hval using (fun x => scores_realized u N hU x P)
  intro M h1 h2
  have hs : ∀ x ∈ Ico X M, X ≤ x ∧ x < 2*X+1 := by
    intro x hx
    exact ⟨(mem_Ico.mp hx).1, (mem_Ico.mp hx).2.trans_le h2⟩
  have h := moving_to_best (Ico X M) hX hP hs w (fun x _ => hw x) (@weighted (u.sig N) P)
  simp only [hval, ← Complex.ofReal_sum, Complex.ofReal_re] at h
  have hp : 0 ≤ (X:ℝ) := by positivity
  refine h.trans ((mul_le_mul_of_nonneg_left
    hz (by positivity)).trans ?_)
  exact le_of_eq (by ring)


theorem MarkedDecay.maximal (u : Cut) (h : MarkedDecay u A) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ P : ℕ in atTop,
    ∀ (d : ℕ) (U : Fin (d+1) → ℤ → ℂ), (∀ i, U i ∈ A.tests) →
      Law.I u (2*P) (scores u P U) ≤ η * P^2 := by
  filter_upwards [h (η/12) (by positivity), eventually_gt_atTop 0] with P hp hP
  intro d V hV
  refine (scores_bound hV hP u (2*P) (by positivity) hp).trans ?_
  push_cast
  exact le_of_eq (by ring)

end Chowla.Wave
