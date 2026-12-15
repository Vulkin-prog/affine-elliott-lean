/- Modified for complex arrays and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.Mellin.Products
public import Chowla.Mellin.GridEstimate
public import Chowla.Mellin.Prime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Maximal interval sums from finite Mellin estimates -/

set_option linter.concreteInstances false

@[expose] public noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

variable [σ₀ : Chowla.Signal]
open Levels.Band MarkedArithmetic

variable {S T : Finset ℕ} {P D H Q Y U τ : ℝ} {q j m : ℕ} {ι : Type*}

theorem cofactor_energy (hY : 0 < Y) (hm : Y ≤ (m:ℝ)) (χ : DirichletCharacter ℂ q)
    (τ : ℝ) (hmom : ∑ n ∈ block Y 4, ν S j n ^ 2 ≤ Y*U^2) :
    ∑ z ∈ grid m, ‖cofactor S Y j χ (τ + time z)‖^2 ≤ 10^9 * (m:ℝ)^2 * (Y*U^2) := by
  have hs (n : ℕ) (hn : n ∈ block Y 4) : Y/10 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 10*Y := by
    obtain ⟨hl,hu⟩ := (mem_block (by positivity)).mp hn
    constructor <;> linarith
  simp_rw [coeff_series]
  refine (weighted_energy _ _ hY hm hs).trans
    (mul_le_mul_of_nonneg_left (le_trans ?_ hmom) (by positivity))
  exact sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (coeff_bound χ S j τ
    (block_pos hY hi)) _

theorem windowed_character (act : Acts T) (hS : BandBounds S P D H) (hT : BandBounds T P Q H)
    (hd : Disjoint S T) (hY : 1 ≤ Y) (hU : 1 ≤ U) (hQ : U^2 ≤ Q)
    (hm : Y ≤ (m:ℝ)) (hm' : (m:ℝ) ≤ 2*Y)
    (χ : DirichletCharacter ℂ q)
    (hmom : ∑ n ∈ block Y 4, ν S j n ^ 2 ≤ Y*U^2)
    (hw : ∑ n ∈ block (Q*Y) 8, (ν S j n * mark T n)^2 ≤ (Q*Y)*U^2)
    (hp : ∀ i ∈ grid m, ∀ z ∈ grid m,
      (mass T)⁻¹ * ‖primeSum T (1 : DirichletCharacter ℂ 1) (time i - time z)‖ ≤
      10^7 * Q * (1/(1+|time i - time z|) + 1/U^4))
    (hl : ∀ z ∈ grid m, ‖cofactor S Y j χ (τ + time z)‖ ≤ 8*Y/U^4)
    {A : Finset ι} {B : ι → Finset ℕ}
    (win : Windows A B (Q*Y)) (hs : A.card * Q^5 ≤ Q*Y) :
    ∑ i ∈ A, ‖∑ n ∈ B i, tagged S T j n * χ n *
      (n:ℂ)^((τ:ℂ)*Complex.I)‖ ≤ (Q*Y)*(10^20/U) := by
  have hq := hT.ppos.trans hT.ple
  have hq' := zero_lt_one.trans_le hq
  have hy := zero_lt_one.trans_le hY
  have hu := zero_lt_one.trans_le hU
  let a := extended S T Y j χ τ
  have ha : ∑ n ∈ block (Q*Y) 8, ‖a n‖^2 ≤ Q*Y*U^2 := by
    refine le_trans (sum_le_sum fun n hn => ?_) hw
    exact pow_le_pow_left₀ (norm_nonneg _) (extended_bound χ S T Y j τ
      (block_pos (mul_pos hq' hy) hn)) 2
  have he : ∑ z ∈ grid m, ‖series (block (Q*Y) 8) a (pos (Q*Y)) (time z)‖^2 ≤
      m * (10^16 * (Q*Y)/U)^2 := by
    dsimp only [a]
    simp_rw [transform_factor act hS hT hd hy]
    let e (z : ℕ × ℕ) (p : ℕ) := osc (τ + time z) (Real.log p)
    refine grid_estimate hq' hU hy hm' (inv_nonneg.mpr hT.mass_pos.le)
      (card_bounds hT).2 (fun p => rot p * χ p) e
      (fun z => ‖cofactor S Y j χ (τ + time z)‖) ?_ ?_
      (fun z hz => pow_le_pow_left₀ (norm_nonneg _) (hl z hz) 2)
      (cofactor_energy hy hm χ τ hmom)
    · intro p _
      rw [norm_mul,norm_rot,one_mul]
      exact χ.norm_le_one _
    intro i hi z hz
    have hker : waveKernel T e i z =
        primeSum T (1 : DirichletCharacter ℂ 1) (time i - time z) := by
      refine sum_congr rfl fun p _ => ?_
      dsimp only [e]
      rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul, ← osc_sub_left,
        add_sub_add_left_eq_sub]
    rw [hker, neg_add_eq_sub, abs_sub_comm]
    exact hp i hi z hz
  have hx : Q*Y ≤ m*Q := by rw [mul_comm Q]; exact mul_le_mul_of_nonneg_right hm hq'.le
  refine le_trans ?_ ((win.localize (by positivity) hq hs hx a hu.le (by positivity :
    0 ≤ 10^16 * (Q*Y)/U) ha he).trans ?_)
  · apply le_of_eq
    exact sum_congr rfl fun i hi => congrArg norm
      (sum_congr rfl fun n hn => (extended_eq hT hy S j χ τ (win.bounds i hi n hn)).symm)
  field_simp
  linarith

end Chowla.Mellin
