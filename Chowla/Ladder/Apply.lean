/- Modified for complex arrays and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.Ladder.TerminalRanges

/-! # From the dyadic estimate to the final sliding estimate -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
set_option linter.concreteInstances false

@[expose] public section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

/-- The analytic input needed for a specific pair of powers and depth. -/
def AtDepth [σ₀ : Signal] (W : Waves) (a A B : ℝ) (J : ℕ) (x : ℝ) : Prop :=
  ∀ (P Q h : ℕ) (S : Finset ℕ),
    TerminalWindow x P Q h S (a/2) (A/2) (2*B) (2*((J:ℝ)+4)) →
    OnDyadic W (fun n => (F S (mark (Law.primes Q)) J n : ℂ)) x h

variable {W : Waves} {X Z b a A B ξ : ℝ} {J H i k : ℕ}

theorem Marked.choose (hm : Marked W) (b : ℝ) :
    ∃ a A B : ℝ, ∃ J : ℕ, Powers b a A B ∧ 2 ≤ J ∧ 20*B ≤ ((J-1:ℕ):ℝ)*a ∧
      ∀ᶠ d in arrays, @AtDepth d.sig W a A B J d.x := by
  obtain ⟨B₀,hB₀,h⟩ := hm
  obtain ⟨a,B,hp⟩ := choose_powers b (show 1 ≤ 2*B₀ by linarith)
  have ha := hp.pos
  have h₁ := h (a/2) (2*B) (by positivity) (by linarith [hp.wide])
  obtain ⟨J,⟨hJ,hJ'⟩,h₂⟩ := ((levels_eventually ha B).and h₁).exists
  refine ⟨a,2*B₀,B,J,hp,hJ,hJ',?_⟩
  unfold AtDepth
  rw [show 2*B₀ / 2 = B₀ by ring]
  exact h₂ _ (by positivity)

/-- The upper bases stay within a fixed logarithmic window of the
initial base, even when the number of earlier changes of length grows. -/
theorem Space.close (e : Space X J) (hp : 0 < i) (hi : Real.log i ≤ R X / 3)
    (hz : 2*X ≤ Z) (hz' : Z ≤ 2*X*height X)
    {x : ℝ} (hx : Z*(i:ℝ)^(J-1)/16 ≤ x) (hx' : x ≤ 4*(Z*(i:ℝ)^(J-1))) :
    |Real.log x - Real.log X| ≤ ((J:ℝ)+10)*R X := by
  have h := e.nearby hp hi hz hz' hx hx'
  have hX' := zero_lt_one.trans e.gt
  have hpos := zero_lt_one.trans h.gt
  have ht := e.height_pos
  have h₁ : x ≤ (8*X*(height X:ℝ))*(i:ℝ)^(J-1) := by
    have h₂ := mul_le_mul_of_nonneg_right hz' (by positivity : 0 ≤ (i:ℝ)^(J-1))
    linarith
  have h₂ := Real.log_le_log hpos h₁
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h₂
  have h₃ := Real.log_le_log hX' (show X ≤ 8*x by linarith [h.far])
  rw [Real.log_mul (by norm_num) (by positivity)] at h₃
  have hp' := log_power_bound (J := J) e.pos.le hi
  have h₄ := mul_nonneg (Nat.cast_nonneg (α := ℝ) J) e.pos.le
  rw [abs_le]
  constructor <;> linarith [e.large,e.log_height,
    Real.log_le_self (by norm_num : (0:ℝ)≤8)]

theorem FixedBands.sliding [σ₀ : Signal] (d : FixedBands X b a A B ξ)
    (e : Space X J)
    (hd : 32*4096 ≤ R X) (hd' : 32*(128*B) ≤ R X)
    (hj : 20*B ≤ ((J-1:ℕ):ℝ)*a)
    (hh : 0 < H) (hh' : H ≤ height X)
    (hz : 2*X ≤ Z) (hz' : Z ≤ 2*X*height X)
    (hr : ∀ x : ℝ, X/8 ≤ x → R x ≤ 2 * R X →
      |Real.log x - Real.log X| ≤ ((J:ℝ)+10)*R X → AtDepth W a A B J x)
    (hi : i ∈ (make a A B (R X) ξ).s) (hk : k ∈ lateBins A B (R X)) :
    Sliding.Estimate W (fun n => (F (narrow ξ i) (mark (row 1 k)) J n : ℂ))
      (Z*(i:ℝ)^(J-1)) (3*(H*i^(J-1))) (1*(Real.log i)^(-(1:ℝ))) := by
  have hx := e.gt
  have hZ : 0 < Z := by linarith
  have hp : 0 < i := lt_of_lt_of_le (by decide) (d.edge_even hi).2
  obtain ⟨hl,hu⟩ := d.edge_bounds hi
  rw [row_full_eq]
  apply onDyadic_estimate (by positivity)
  intro x hx hx'
  have h := e.nearby hp hu hz hz' hx hx'
  refine ⟨hr x h.far h.hi (e.close hp hu hz hz' hx hx') _ _ _ _ (d.window e h hd hd' hj hh hh' hi hk),?_⟩
  rw [one_mul,Real.rpow_neg_one,← one_div]
  exact one_div_le_one_div_of_le ((mul_pos d.exponents.pos d.pos).trans_le hl)
    (by linarith [h.lo,d.positive])

end Chowla.Ladder
