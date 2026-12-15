module

public import Chowla.LogWeight.Tuples
public import Mathlib.Tactic.Linarith

/-! # Uniform cofactor bounds at all grid frequencies

Removing an ordered tuple uses at most j logarithmic prime ranges.
Two further ranges cover the large prime band and the small common
divisor of a residue class with its modulus.
-/
set_option linter.concreteInstances false

@[expose] public noncomputable section
open Finset Real
namespace Chowla.Mellin
open Ladder Terminal MarkedArithmetic LogWeight

variable {S : Finset ℕ} {X D Q P H s : ℝ} {j g q A k : ℕ}

theorem divisor_size (hS : BandBounds S P D H) (hDQ : D ≤ Q)
    (v : Fin j → ↥S) :
    0 < divisor v ∧ (divisor v:ℝ) ≤ (2*Q)^j := by
  refine ⟨prod_pos (fun i _ => (hS.prime _ (v i).property).pos), ?_⟩
  rw [divisor,Nat.cast_prod]
  have hh : (∏ _i : Fin j, (2*Q)) = (2*Q)^j := by
    rw [prod_const,card_univ,Fintype.card_fin]
  refine le_trans ?_ hh.le
  exact prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ =>
    (hS.span _ (v i).property).2.le.trans
      (mul_le_mul_of_nonneg_left hDQ (by norm_num)))

/-- The logarithmic window after four sharp truncations. -/
theorem divided_window (hX : 0 < X) (hg : 1 ≤ g)
    (hg' : (g:ℝ) ≤ Q) (hL : ((j:ℝ)+2)*log (2*Q) + 8 ≤ A * R X)
    (hA : A * R X ≤ log X) {d : ℕ}
    (hd : 0 < d) (hd' : (d:ℝ) ≤ (2*Q)^j) :
    8 ≤ X / g / Q / d ∧
      ∀ y : ℝ, X / g / Q / d / 8 ≤ y → y ≤ 4*(X / g / Q / d) →
        |log y - log X| ≤ A * R X := by
  have hg₁ : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hq := hg₁.trans hg'
  have hq' := zero_lt_one.trans_le hq
  have hg₀ := zero_lt_one.trans_le hg₁
  have hd₁ : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hlog := log_le_log (by positivity) hd'
  rw [log_pow] at hlog
  have hlow : 8 ≤ log (X / g / Q / d) := by
    rw [log_div (by positivity) (by positivity), log_div (by positivity) hq'.ne',
        log_div hX.ne' hg₀.ne']
    linarith [log_le_log hg₀ hg',log_le_log hq' (show Q ≤ 2*Q by linarith)]
  have h₈ : 8 ≤ X / g / Q / d := by
    linarith [log_le_sub_one_of_pos (show 0 < X / g / Q / d by positivity)]
  refine ⟨h₈,fun y hl hu => ?_⟩
  have hy : 0 < y := by linarith
  have h₁ := log_le_log (by positivity) hl
  have h₂ := log_le_log hy hu
  rw [log_div (by positivity) (by norm_num)] at h₁
  rw [log_mul (by norm_num) (by positivity)] at h₂
  rw [log_div (by positivity) (by positivity), log_div (by positivity) hq'.ne',
      log_div hX.ne' hg₀.ne'] at h₁ h₂
  have h₃ := log_nonneg (by linarith : 1 ≤ 2*Q)
  rw [abs_le]
  constructor
  · linarith [log_le_log hg₀ hg',log_le_log hq' (show Q ≤ 2*Q by linarith),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  linarith [log_nonneg hg₁,log_nonneg hq,log_nonneg hd₁,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) h₃]

theorem cofactor_bound [σ₀ : Signal] (ht : TestsAt A X) (hk : k+1 ≤ A)
    (hX : 0 < X) (hr : 4 ≤ log (R X))
    (hS : BandBounds S P D H) (hDQ : D ≤ Q) (act : Acts S)
    (hg : 1 ≤ g) (hg' : (g:ℝ) ≤ Q)
    (hL : ((j:ℝ)+2)*log (2*Q) + 8 ≤ A * R X) (hA : A * R X ≤ log X)
    [NeZero q] (χ : DirichletCharacter ℂ q) (hq : log q ≤ A * R X)
    (hs : |s| ≤ X^A) :
    ‖cofactor S (X/g/Q) j χ s‖ ≤ 8*(X/g/Q)/(rate X k)^4 := by
  have hg₀ : 0 < g := hg
  have hq₀ : 0 < Q := lt_of_lt_of_le (by positivity) hg'
  have hw (v : Fin j → ↥S) :=
    divided_window hX hg hg' hL hA (divisor_size hS hDQ v).1 (divisor_size hS hDQ v).2
  refine marked χ s (by positivity) (pow_pos (rate_pos X k) 4) act
    (fun v => (divisor_size hS hDQ v).1) (fun v => (hw v).1) ?_
  intro v y hl hu
  have hy : 0 < y := by linarith [(hw v).1]
  have hh := ht.twist _ hk q hq χ s hs y hy ((hw v).2 y hl hu)
  exact (mul_le_mul_of_nonneg_left
    (rate_nat_pow (by simpa using hr) (by linarith) k) (norm_nonneg _)).trans hh

end Chowla.Mellin
