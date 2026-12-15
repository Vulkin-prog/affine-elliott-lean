module

public import AffineElliott.PacketLaw
public import AffineElliott.LogShort
public import AffineElliott.RealReduction

/-! # An unconditional formula for rough-part phases in the small cutoff range -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X y A δ : ℝ} {I : Finset ℕ}

theorem rough_wave_joint (ha : Forms a b) (hx : (formSize a b:ℝ) ≤ X)
    (hi : InScale X I) (hy : 0 ≤ y) (t : Fin k → ℝ) :
    joint a b (fun i => roughWave y (t i)) (fun _ => 1) I =
    joint a b (fun i => positivePart (smoothPacket y (t i)))
      (fun n => 1 * wave (logPhase a b t) n) I := by
  refine sum_congr rfl fun n hn => ?_
  have h (i) := (mem_Ioc.mp (lin_in_scale ha hx hi n hn i)).1
  simp only [fun i => roughWave_factor hy (t i) (h i),logWave_integer _ h,
    prod_mul_distrib,positivePart,fun i => (h i).ne',ite_false,one_mul,mul_comm]

/-- The rough parts are tested directly at polynomial heights, with no
restriction on the lower growth of y. The real phase and the finite-prime
factor are separated by the real-variable part of the proof of Theorem 4.1. -/
theorem rough_wave_formula (ha : Forms a b) (hA : 1 ≤ A) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, 0 ≤ y → y ≤ splitScale X 1 →
      ∀ t : Fin k → ℝ, (∀ i, |t i| ≤ X^A) → ∀ I : Finset ℕ, InScale X I →
      ‖joint a b (fun i => roughWave y (t i)) (fun _ => 1) I -
        waveProduct a b y t * cellIntegral (logPhase a b t) I‖ ≤ δ*X := by
  obtain ⟨η,hη,hs⟩ := log_short ha A hA
  filter_upwards [short_transfer ha one_pos (α:=1) le_rfl 1 hη hδ,hs,
    eventually_ge_atTop (formSize a b:ℝ),eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop 1] with X he hs hx hx' hl y hy hy' t ht I hi
  rw [rough_wave_joint ha hx hi hy t]
  exact he _ _ (Weight.unit 1) (fun _ => (wave_norm _ _).le) I hi _
    ((cellIntegral_bound _ _).trans (hi.card_le hx')) (hs t ht I hi)
    (fun _ => 1) (fun _ => one_pos) (fun _ => by simpa only [Nat.cast_one,rpow_one])
    (fun _ => (1:DirichletCharacter ℂ 1)) _ (fun _ => smoothPacket_match hy hy' _)
    _ (waveProduct_residue ha y t)

theorem polylog_below (hA : 0 < A) :
    ∀ᶠ Y : ℝ in atTop, ∀ X : ℝ, 1 < X → X ≤ Y^2 → (log X)^A ≤ splitScale Y 1 := by
  filter_upwards [loglog_power 1 (show (0:ℝ)<1/3 by norm_num) (2*A) (by positivity),
    loglog_grows.eventually_ge_atTop (log 2),eventually_gt_atTop 1]
      with Y he hl hy X hx h
  have hy' := zero_lt_one.trans hy
  have hh := log_le_log (zero_lt_one.trans hx) h
  rw [log_pow,Nat.cast_ofNat] at hh
  rw [splitScale,← log_le_iff_le_exp (by exact rpow_pos_of_pos (log_pos hx) A),
    log_rpow (log_pos hx)]
  have hh' := log_le_log (log_pos hx) hh
  rw [log_mul (by norm_num) (log_pos hy).ne'] at hh'
  rw [pow_one] at he
  linarith only [he,mul_le_mul_of_nonneg_left hh' hA.le,mul_le_mul_of_nonneg_left hl hA.le]

end
end AffineElliott
end
