module

public import AffineElliott.Deficit
public import AffineElliott.PeriodicForms

/-! # Retaining the full dependence on small prime powers -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {W J n m : ℕ} {f : ℕ → ℂ}

theorem smooth_congr (hn : 0 < n) (hm : 0 < m) (hc : BelowCap W.factorial J n)
    (h : n ≡ m [MOD W.factorial^J]) : smooth W n = smooth W m := by
  apply Nat.eq_of_factorization_eq (parts_pos W hn).1.ne' (parts_pos W hm).1.ne'
  intro p
  simp only [factor_smooth,Nat.cast_le]
  split
  next hw =>
    by_cases hp : p.Prime
    · have hd := Nat.dvd_factorial hp.pos hw
      have hb := hc p (Nat.mem_primeFactors.mpr ⟨hp,hd,W.factorial_ne_zero⟩)
      rw [hp.pow_dvd_iff_le_factorization hn.ne'] at hb
      have he (l : ℕ) (hl : l ≤ J) : l ≤ n.factorization p ↔ l ≤ m.factorization p := by
        rw [← hp.pow_dvd_iff_le_factorization hn.ne',← hp.pow_dvd_iff_le_factorization hm.ne']
        exact h.dvd_iff ((pow_dvd_pow p hl).trans (pow_dvd_pow_of_dvd hd J))
      have h₁ := (he _ (le_of_not_ge hb)).mp le_rfl
      have h₂ := mt (he J le_rfl).mpr hb
      exact h₁.antisymm ((he _ (le_of_not_ge h₂)).mpr le_rfl)
    rw [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime _ hp]
  rfl

def smallPeriod (W : ℕ) := W.factorial^(W+2)

theorem smallPeriod_pos (W : ℕ) : 0 < smallPeriod W := pow_pos W.factorial_pos _

def smallCap (W : ℕ) (f : ℕ → ℂ) := periodicLift (smallPeriod W) (fun n => f (smooth W n))

theorem smallCap_weight (W : ℕ) (hf : MultiplicativeDisk f) : Weight (smallPeriod W) (smallCap W f) :=
  lift_disk (smallPeriod_pos W) fun _ hn => hf.2.1 _ (parts_pos _ hn).1

theorem smallCap_exact (f : ℕ → ℂ) (hn : 0 < n) (hc : BelowCap W.factorial (W+2) n) :
    smallCap W f n = f (smooth W n) := by
  have h := smallPeriod_pos W
  exact congrArg f (smooth_congr hn (by omega : 0 < n % smallPeriod W + smallPeriod W)
    hc (by simp [smallPeriod,Nat.ModEq])).symm

theorem smallCap_total (hf : MultiplicativeDisk f) (hW : 0 < W) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖f (smooth W n) - smallCap W f n‖ ≤ 2*N / (W:ℝ) := by
  apply (cap_error W.factorial W N (fun _ hn => hf.2.1 _ (parts_pos W hn).1)
    (fun n _ => (smallCap_weight W hf).2 n) (fun _ hn hc => (smallCap_exact f hn hc).symm)).trans
  exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hW)
    (by exact_mod_cast (Nat.lt_two_pow_self (n:=W)).le)

end
end AffineElliott
end
