module

public import AffineElliott.OneFront
public import AffineElliott.PhaseWindow

/-! # Abel summation inside the normalized interval Gowers seminorm -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


theorem blockGowers_zero (d l m : ℕ) : blockGowers (d+1) (fun _ => 0) l m = 0 := by
  simpa using blockGowers_scale 0 d (fun _ => 0) l m

open OAI.Erdos3
namespace Stretch
variable {a l m t d M : ℕ} {b : ℤ} {f w : ℕ → ℂ}
variable {δ U : ℝ}

def residue (l t : ℕ) (w f : ℕ → ℂ) (n : ℕ) :=
  if n < l+t then (w n - w (l+t))*f n else 0

theorem residue_next (l t : ℕ) (w f : ℕ → ℂ) :
    residue l (t+1) w f = fun n =>
      residue l t w f n + (w (l+t) - w (l+t+1))*front l (t+1) f n := by
  funext n
  simp only [residue,front,← add_assoc]
  rcases lt_trichotomy n (l+t) with h|h|h
  · rw [ite_eq_left (by omega),ite_eq_left h,ite_eq_left (by omega)]
    ring
  · simp [h]
  simp [show ¬ n < l+t+1 by omega,h.not_gt]

/-- Uniformly small initial segments control every multiplier with bounded
total variation. We use a common bound on its adjacent increments. -/
theorem abel (hU : 0 ≤ U)
    (hf : ∀ t : ℕ, t ≤ m → blockGowers (d+1) (front l t f) l m ≤ δ)
    (hw : ∀ n, ‖w n‖ ≤ 1) (hd : ∀ n ∈ Ico l (l+m), ‖w (n+1)-w n‖ ≤ U) :
    blockGowers (d+1) (fun n => w n * f n) l m ≤ (m*U+1)*δ := by
  have hh (t) (ht : t ≤ m) : blockGowers (d+1) (residue l t w f) l m ≤ (t*U)*δ := by
    induction t with
    | zero =>
      rw [blockGowers_congr (u:=l) (r:=m) (F:=residue l 0 w f) (G:=fun _ => 0) (fun n hn => ite_eq_right
        (show ¬ n < l+0 by have := mem_Ico.mp hn;omega)),blockGowers_zero]
      simp
    | succ t ih =>
      rw [residue_next]
      refine (blockGowers_add _ _ _ _ _).trans ?_
      rw [blockGowers_scale,norm_sub_rev]
      refine (add_le_add (ih (by omega)) (mul_le_mul
        (hd (l+t) (mem_Ico.mpr (by omega))) (hf (t+1) ht) (blockGowers_nonneg _ _ _ _) hU)).trans_eq ?_
      push_cast
      ring
  have he : ∀ n ∈ Ico l (l+m), w n * f n =
      residue l m w f n + w (l+m)*front l m f n := by
    intro n hn
    rw [residue,front,ite_eq_left (mem_Ico.mp hn).2,ite_eq_left (mem_Ico.mp hn).2]
    ring
  rw [blockGowers_congr he]
  refine (blockGowers_add _ _ _ _ _).trans ?_
  rw [blockGowers_scale,add_mul]
  exact add_le_add (hh _ le_rfl) (mul_le_mul (hw _) (hf _ le_rfl)
    (blockGowers_nonneg _ _ _ _) zero_le_one)

end Stretch

variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X K : ℝ}

theorem log_increments (ha : Forms a b) (hX : 1 ≤ X)
    (hx : 2*shiftRadius (beta a b) ≤ X) {t : Fin k → ℝ} (ht : Resonance (beta a b) t X K)
    (n : ℕ) (hn : n ∈ closedDyad X) :
    ‖wave (logPhase a b t) (↑(n+1:ℕ)) - wave (logPhase a b t) n‖ ≤
      slopeCost (beta a b) 0 * (k*K) / X := by
  have hx' := zero_lt_one.trans_le hX
  have hi := closedDyad_inScale hx'.le
  have hf : Differentiates (closedDyad X) (logPhase a b t) (logSlope (beta a b) t 0) :=
    fun x h => logPhase_deriv ha t (translate_pos hx (h.bounds hi hX).1)
  have hu : ∀ x, Cells (closedDyad X) x →
      |logSlope (beta a b) t 0 x| ≤ slopeCost (beta a b) 0 * (k*K) / X := by
    intro x h
    refine (slope_upper ha.2.2 hx (h.bounds hi hX).1 t 0).trans ?_
    rw [pow_one]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ht.total hx') (slopeCost_nonneg _ _)) hx'.le
  push_cast
  simpa using hf.wave_bound hi hu ⟨n,hn,le_rfl,by linarith⟩
    ⟨n,hn,by linarith,le_rfl⟩ (show (n:ℝ) ≤ n+1 by linarith)

end
end AffineElliott
end
