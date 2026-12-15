module

public import AffineElliott.ShiftSquare
public import AffineElliott.PeriodicWave

/-! # Iterated van der Corput cancellation on a grid of period multiples -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {I : Finset ℕ} {X L U V T : ℝ} {H W P d : ℕ} {φ : ℝ → ℝ} {w : ℕ → ℂ}

def pairWeight (w : ℕ → ℂ) (n : ℕ) := w n * conj (w n)

theorem pair_period (hw : Weight P w) : Weight P (pairWeight w) := by
  refine ⟨fun n => by simp only [pairWeight,hw.1 n],fun n => ?_⟩
  rw [pairWeight,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw.2 _)).trans (hw.2 _)

theorem wave_pair (hw : Weight P w) (I : Finset ℕ) (φ : ℝ → ℝ) {h : ℕ} (hd : P ∣ h) :
    shiftSum I (fun n => w n * wave φ n) h =
      ∑ n ∈ overlap I h, pairWeight w n * wave (forward φ h) n := by
  refine sum_congr rfl fun n _ => ?_
  simp only [periodic_enlarge hw.1 hd n,Nat.cast_add,wave_forward,pairWeight,map_mul]
  ring

theorem save_step (hx : 1 ≤ X) (ht : 1 ≤ T) (hh : T^2 ≤ H)
    {S : ℝ} (hs : S^2 ≤ 3*X * (2*X/H + 9*X/T^2)) : S ≤ 9*X/T := by
  have hx' := zero_lt_one.trans_le hx
  have ht' := zero_lt_one.trans_le ht
  have he := div_le_div_of_nonneg_left (show 0 ≤ 2*X by positivity) (sq_pos_of_pos ht') hh
  have h : S^2 ≤ (9*X/T)^2 := by
    refine hs.trans ((mul_le_mul_of_nonneg_left (add_le_add_left he _) (by positivity)).trans ?_)
    field_simp
    nlinarith
  exact le_of_sq_le_sq h (by positivity)

/-- Test only the range of products of nonzero shifts. -/
def GridBound (X T L U V : ℝ) (P W H d : ℕ) :=
  ∀ r : ℝ, (W:ℝ)^d ≤ r → r ≤ ((H:ℝ)*W)^d →
    4*P + (2*X)*((2*P+1)*(U*r)) + (2/(L*r) + (2*X)*((V*r)/(L*r)^2)) ≤ 9*X/T^(2^d)

theorem GridBound.step (hb : GridBound X T L U V P W H (d+1))
    {h : ℕ} (hl : W ≤ h) (hu : h ≤ H*W) :
    GridBound X (T^2) (L*h) (U*h) (V*h) P W H d := by
  intro r hr hr₂
  have hr' : 0 ≤ r := (by positivity : (0:ℝ) ≤ W^d).trans hr
  have e := hb ((h:ℝ)*r) (by rw [pow_succ']; exact mul_le_mul (Nat.cast_le.mpr hl) hr (by positivity) (by positivity)) (by
      rw [pow_succ']
      exact mul_le_mul (by exact_mod_cast hu) hr₂ hr' (by positivity))
  rw [pow_succ' (2:ℕ) d,pow_mul] at e
  simpa only [mul_assoc] using e

/-- The shift grid starts at W. Only equal shifts in the square expansion
need the trivial bound. There is no exceptional set of small nonzero shifts. -/
theorem grid_cancellation (hi : InScale X I) (hx : 1 ≤ X)
    (hw : Weight P w) (hp : 0 < P) (hd : P ∣ W) (hW : 0 < W)
    (h₀ : (↑(H*W):ℝ) ≤ X) (ht : 1 ≤ T) (hH : T^(2^d) ≤ H)
    (hφ : Jet I φ d L U V) (hl : 0 < L) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hb : GridBound X T L U V P W H d) :
    ‖∑ n ∈ I, w n * wave φ n‖ ≤ 9*X/T := by
  induction d generalizing I φ L U V T w with
  | zero =>
    have e := hb 1 (by simp) (by simp)
    simp only [pow_zero,pow_one,mul_one] at e
    exact (hφ.sum hi hl hp hw).trans (le_trans (by gcongr <;> exact hi.card_le hx) e)
  | succ d ih =>
    have ht' := zero_lt_one.trans_le ht
    have hH' : 0 < H := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hH)
    have ht₂ : T^2 ≤ H := (pow_le_pow_right₀ ht (show 2 ≤ 2^(d+1) from
      le_self_pow₀ (by decide) (by omega))).trans hH
    apply save_step hx ht ht₂
    apply shift_square hi hx (fun n => by rw [norm_mul,wave_norm,mul_one]; exact hw.2 n)
      hH' h₀ (by positivity)
    intro h h₁ h₂
    rw [wave_pair hw I φ (dvd_mul_of_dvd_right hd h)]
    have h₃ := Nat.mul_pos h₁ hW
    rw [pow_succ',pow_mul] at hH
    exact ih (hi.overlap _) (pair_period hw) (one_le_pow₀ ht) hH (hφ.difference hi _)
      (by positivity) (by positivity) (by positivity)
      (hb.step (Nat.le_mul_of_pos_left _ h₁) (Nat.mul_le_mul_right _ h₂))

end
end AffineElliott
end
