module

public import AffineElliott.PolyPhase
public import Mathlib.Algebra.Order.Round

/-! # Amplification of distance to an integer through consecutive multiples -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


def intGap (t : ℝ) := |t - round t|

theorem intGap_nonneg (t : ℝ) : 0 ≤ intGap t := abs_nonneg _

theorem intGap_le (t : ℝ) (z : ℤ) : intGap t ≤ |t-z| := round_le t z

theorem intGap_mul (n : ℕ) (t : ℝ) :
    intGap (n*t) ≤ n * intGap t := by
  apply (intGap_le _ (n * round t)).trans_eq
  rw [Int.cast_mul, Int.cast_natCast, ← mul_sub,abs_mul,Nat.abs_cast]
  rfl

theorem intGap_enlarge {m n : ℕ} (h : 0 < m) (hd : m ∣ n) (t : ℝ) :
    intGap (n*t) ≤ n * intGap (m*t) := by
  obtain ⟨a,rfl⟩ := hd
  rw [Nat.cast_mul,mul_comm (m:ℝ),mul_assoc]
  exact (intGap_mul a _).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast h)) (intGap_nonneg _))

theorem intGap_turn (x : ℝ) : 4*intGap x ≤ ‖turn x - 1‖ := by
  let t := x - round x
  have ht : |t| ≤ 1/2 := abs_sub_round _
  have he : turn x = Complex.exp (Complex.I * (↑(2*Real.pi*t):ℂ)) := by
    have h : turn t = turn x := by rw [show t = x - round x from rfl,turn_sub,turn_int,map_one,mul_one]
    rw [← h, turn]
    congr 1
    push_cast
    ring
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    show 2*Real.pi*t/2 = Real.pi*t by ring]
  have hp := Real.pi_pos
  have hr : |Real.pi*t| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos hp]
    linarith only [mul_le_mul_of_nonneg_left ht hp.le]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hr) (by norm_num))
  rw [abs_mul,abs_of_pos hp]
  change 4 * |t| ≤ _
  apply le_of_eq
  field_simp
  ring

theorem turn_diff (x y : ℝ) : ‖turn x - turn y‖ ≤ 2*Real.pi*|x-y| := by
  let f := fun t => 2*Real.pi*t
  have he (t) : turn t = wave f t := by
    rw [turn,wave]
    congr 1
    dsimp [f]
    push_cast
    ring
  rw [he,he]
  apply (wave_diff _ y x).trans_eq
  rw [show f x - f y = 2*Real.pi*(x-y) by unfold f; ring,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]

theorem intGap_multiples {t ε : ℝ} {N : ℕ} (hN : 0 < N) (he : ε < 1/4)
    (h : ∀ j : ℕ, 0 < j → j ≤ N → intGap (j*t) ≤ ε) :
    N * intGap t ≤ ε := by
  have h1 : intGap t ≤ ε := by simpa using h 1 one_pos hN
  have h0 := (intGap_nonneg t).trans h1
  have hh (j : ℕ) (hj : j ≤ N) : j * intGap t ≤ ε := by
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      have h₁ := ih (Nat.le_of_succ_le hj)
      have h₂ : |((j+1:ℕ):ℝ)*t - ((↑(j+1:ℕ) * round t : ℤ):ℝ)| = ((j+1:ℕ):ℝ) * intGap t := by
        rw [Int.cast_mul,Int.cast_natCast,← mul_sub,abs_mul,Nat.abs_cast]
        rfl
      have h₃ : |((j+1:ℕ):ℝ)*t - ((↑(j+1:ℕ) * round t : ℤ):ℝ)| < 1/2 := by
        rw [h₂,Nat.cast_succ,add_mul,one_mul]
        linarith
      have hr : round (((j+1:ℕ):ℝ)*t) = (j+1:ℕ) * round t := by
        rw [round_eq_iff, Set.mem_Ico]
        obtain ⟨hl,hu⟩ := abs_lt.mp h₃
        constructor <;> linarith
      have h' := h (j+1) (Nat.succ_pos _) hj
      rwa [intGap,hr,h₂] at h'
  exact hh _ le_rfl

theorem intGap_dense_grid {H d : ℕ} (hH : 0 < H) (hd : 0 < d)
    {X L t : ℝ} (hx : 2*(H:ℝ) ≤ X) (hL : 0 ≤ L) (hl : 4*L < X)
    (h : ∀ n : ℕ, 0 < n → (↑(H*n):ℝ) ≤ X → intGap (n*t) ≤ L / X^d) :
    intGap t ≤ 2*H*L/X^(d+1) := by
  let N := ⌊X/H⌋₊
  have hx₀ : 0 < X := by linarith
  have h' : 2 ≤ X/H := (le_div_iff₀ (by positivity)).mpr hx
  have hu : (N:ℝ) ≤ X/H := Nat.floor_le (by positivity)
  have h₁ : X/H < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have hn : 0 < N := Nat.cast_pos (α:=ℝ) |>.mp (by linarith)
  have he : L / X^d < 1/4 := by
    rw [div_lt_iff₀ (by positivity)]
    have hy : 1 ≤ X := by linarith [show (1:ℝ) ≤ H by exact_mod_cast hH]
    linarith [le_self_pow₀ hy hd.ne']
  have hi := intGap_multiples (t:=t) hn he (fun j hj hj' => h j hj (by
    rw [Nat.cast_mul,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp ((Nat.cast_le.mpr hj').trans hu)))
  have hn' : X/(2*H) ≤ N := by rw [show X/(2*H)=X/H/2 by ring]; linarith
  have h₃ := (mul_le_mul_of_nonneg_right hn' (intGap_nonneg t)).trans hi
  rw [pow_succ]
  field_simp at h₃ ⊢
  linarith

end
end AffineElliott
end
