module

public import Chowla.PrimeTwist.Fejer
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # Extracting one Fourier coefficient on a bounded interval

Half-period translation followed by averaging kills one nonzero frequency
at a time. The resulting interval is uniform in all the coefficients.
-/
@[expose] public noncomputable section
open Finset Filter
open scoped ComplexConjugate
namespace Chowla.Tuning
open PrimeTwist.Spectrum

lemma osc_add_time (x y a : ℝ) : osc (x+y) a = osc x a * osc y a := by
  rw [osc,osc,osc,← Complex.exp_add]
  push_cast
  ring_nf

lemma osc_half {a : ℝ} (ha : a ≠ 0) : osc (Real.pi/a) a = -1 := by
  rw [osc,mul_div_cancel₀ Real.pi ha,mul_comm,Complex.exp_pi_mul_I]

variable {ι : Type*}

/-- The constant term is controlled on a bounded interval. -/
theorem isolate (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, w i ≠ 0) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ (c : ι → ℂ) (z : ℂ) (M : ℝ),
      (∀ t : ℝ, |t| ≤ T → ‖z + ∑ i ∈ s, c i * osc t (w i)‖ ≤ M) → ‖z‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0,le_rfl,fun _ _ _ h => by simpa using h 0 (by simp)⟩
  | @insert j s hj ih =>
    obtain ⟨T,hT,h⟩ := ih (fun i hi => hw i (mem_insert_of_mem hi))
    let a := Real.pi / w j
    have ha : osc a (w j) = -1 := osc_half (hw j (mem_insert_self ..))
    refine ⟨T+|a|,by positivity,fun c z M hb => ?_⟩
    let f := fun t => z + ∑ i ∈ insert j s, c i * osc t (w i)
    apply h (fun i => c i * ((1 + osc a (w i))/2)) z M
    intro t ht
    have e : z + ∑ i ∈ s, c i * ((1 + osc a (w i))/2) * osc t (w i) =
        (f t + f (t+a))/2 := by
      simp only [f, sum_insert hj,osc_add_time,ha]
      rw [show (∑ i ∈ s, c i * ((1 + osc a (w i))/2) * osc t (w i)) =
          ((∑ i ∈ s, c i * osc t (w i)) +
          ∑ i ∈ s, c i * (osc t (w i) * osc a (w i)))/2 by
        rw [← sum_add_distrib,sum_div]
        exact sum_congr rfl fun _ _ => by ring]
      ring
    rw [e,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (norm_add_le _ _).trans ((add_le_add (hb t (by linarith [abs_nonneg a]))
      (hb (t+a) ((abs_add_le ..).trans (by linarith)))).trans_eq (by ring))

theorem coefficient (s : Finset ι) (w : ι → ℝ) (hw : Function.Injective w) :
    ∀ᶠ T : ℝ in atTop, ∀ i ∈ s, ∀ (c : ι → ℂ) (M : ℝ),
      (∀ t : ℝ, |t| ≤ T → ‖∑ j ∈ s, c j * osc t (w j)‖ ≤ M) → ‖c i‖ ≤ M := by
  classical
  refine s.eventually_all.mpr fun i hi => ?_
  obtain ⟨T,_,h⟩ := isolate (s.erase i) (fun j => w j - w i)
    fun j hj => sub_ne_zero.mpr (hw.ne (mem_erase.mp hj).1)
  filter_upwards [eventually_ge_atTop T] with B hb c M hm
  apply h c _ M
  intro t ht
  have e : c i + ∑ j ∈ s.erase i, c j * osc t (w j - w i) =
      (∑ j ∈ s, c j * osc t (w j)) * conj (osc t (w i)) := by
    rw [sum_mul,← add_sum_erase _ _ hi]
    congr 1
    · rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_osc]
      simp
    exact sum_congr rfl fun j _ => by rw [osc_sub, mul_assoc]
  rw [e,norm_mul,Complex.norm_conj,norm_osc,mul_one]
  exact hm t (ht.trans hb)

end Chowla.Tuning
