module

public import AffineElliott.PDPartition
public import AffineElliott.SmoothTail

/-! # A prime quadrature rule for Lipschitz functions via the first Mertens theorem -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory

def logWeight (p : ℕ) := log p / (p:ℝ)

def weightPrefix (n : ℕ) := ∑ p ∈ n.primesLE, logWeight p

def primeQuadrature (X : ℝ) (g : ℝ → ℝ) :=
  ∑ p ∈ ⌊X⌋₊.primesLE, logWeight p * g (log p / log X)

variable {X K W : ℝ} {n p : ℕ} {g : ℝ → ℝ}

theorem weight_mertens (hX : 1 ≤ X) : |weightPrefix ⌊X⌋₊ - log X| ≤ 8 := by
  rw [weightPrefix, Nat.primesLE_eq_filter_Ioc_zero]
  apply (Erdos970.Mertens.sum_log_prime_div_eq_log hX).trans
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

theorem logWeight_range (hp : p.Prime) : logWeight p ∈ unitInterval := by
  have h : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have h' := zero_lt_one.trans_le h
  exact ⟨div_nonneg (log_nonneg h) h'.le, (div_le_one h').mpr
    ((log_le_sub_one_of_pos h').trans (sub_le_self _ zero_le_one))⟩

theorem weight_succ (n : ℕ) :
    weightPrefix (n+1) = weightPrefix n + if (n+1).Prime then logWeight (n+1) else 0 := by
  unfold weightPrefix
  rw [Nat.primesLE_succ]
  split_ifs
  · rw [sum_insert (by simp [Nat.mem_primesLE]), add_comm]
  · simp

theorem primeHeight (hX : 1 < X) (hp : p ∈ ⌊X⌋₊.primesLE) : log p / log X ∈ unitInterval := by
  obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
  have hx := zero_lt_one.trans hX
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hc : (p:ℝ) ≤ X := (Nat.le_floor_iff hx.le).mp hle
  exact ⟨div_nonneg (log_nonneg (by exact_mod_cast hp.one_le)) (log_pos hX).le,
    (div_le_one (log_pos hX)).mpr (log_le_log hp' hc)⟩

/-- All the points of the interval assigned to a prime lie within 17/W
of its logarithmic height, where W denotes the total prime weight. -/
theorem weight_cell (hX : 1 < X) (hW : 0 < W) (hw : |W-log X| ≤ 8)
    (hp : n+1 ∈ ⌊X⌋₊.primesLE) {t : ℝ}
    (ht : t ∈ Set.Ioc (weightPrefix n / W) (weightPrefix (n+1) / W)) :
    W * |log (n+1:ℕ) / log X - t| ≤ 17 := by
  have hh := primeHeight hX hp
  have he := weight_mertens (show (1:ℝ) ≤ (n+1:ℕ) by exact_mod_cast Nat.succ_pos n)
  rw [Nat.floor_natCast] at he
  have hb : |(W-log X) * (log (n+1:ℕ) / log X)| ≤ 8 := by
    rw [abs_mul, abs_of_nonneg hh.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hh.2).trans hw
  have e : log X * (log (n+1:ℕ) / log X) = log (n+1:ℕ) :=
    mul_div_cancel₀ _ (log_pos hX).ne'
  have h₁ := (div_lt_iff₀ hW).mp ht.1
  have h₂ := (le_div_iff₀ hW).mp ht.2
  have hp' := (Nat.mem_primesLE.mp hp).2
  have had := weight_succ n
  rw [ite_eq_left hp'] at had
  rw [← abs_of_pos hW, ← abs_mul, abs_le]
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  obtain ⟨hl',hu'⟩ := abs_le.mp he
  constructor <;> linarith [(logWeight_range hp').2]

theorem weight_integral_cell (hX : 1 < X) (hW : 0 < W) (hw : |W-log X| ≤ 8)
    (hp : n+1 ∈ ⌊X⌋₊.primesLE) (hg : RLip K g) (hk : 0 ≤ K) :
    |logWeight (n+1) * g (log (n+1:ℕ)/log X) -
      W * ∫ t in weightPrefix n / W..weightPrefix (n+1) / W, g t| ≤
      17*K*(weightPrefix (n+1) / W - weightPrefix n / W) := by
  let a := weightPrefix n / W
  let b := weightPrefix (n+1) / W
  let u := log (n+1:ℕ) / log X
  have hp' := (Nat.mem_primesLE.mp hp).2
  have hw' := weight_succ n
  rw [ite_eq_left hp'] at hw'
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith [(logWeight_range hp').1]) hW.le
  have hb : W * (b-a) = logWeight (n+1) := by
    unfold a b
    rw [← sub_div, mul_div_cancel₀ _ hW.ne', hw', add_sub_cancel_left]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 17*K)
    (f := fun t => W * (g u - g t)) (by
      intro t ht
      rw [Set.uIoc_of_le hab] at ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hW]
      calc
        _ ≤ W * (K * |u-t|) := mul_le_mul_of_nonneg_left (by
          simpa [Real.dist_eq] using hg u t) hW.le
        _ = W * |u-t| * K := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (weight_cell hX hW hw hp ht) hk)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (hg.cont.intervalIntegrable a b),
    intervalIntegral.integral_const, smul_eq_mul, mul_sub, ← mul_assoc, hb,
    abs_of_nonneg (sub_nonneg.mpr hab)] at h
  exact h

end
end AffineElliott
end
