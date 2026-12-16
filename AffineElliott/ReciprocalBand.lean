module

public import AffineElliott.Halasz
public import OAI.NumberTheory.TwoPoint.Bounds.PrimeReciprocalTheorem

/-! # Reciprocal mass in a fixed real power band -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace RoughPair

open Asymptotics Erdos970.Mertens

theorem prime_sum_eq (x : ℝ) : (∑ p ∈ primes x, 1/(p:ℝ)) =
    log (log x) + Erdos970.Mertens.M + E₂p x := by
  have h : primes x = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [primes,mem_filter,mem_range,mem_Ioc,Nat.lt_succ_iff]
    exact ⟨fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  rw [h,sum_prime_div_eq]

theorem reciprocal_power_limit {A : ℝ} (ha : 1 ≤ A) :
    Tendsto (fun L : ℝ => ∑ p ∈ primes (L^A) \ primes L, 1/(p:ℝ)) atTop (𝓝 (log A)) := by
  have hm : Tendsto E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp E₂p.bound'
  have ha' : 0 < A := zero_lt_one.trans_le ha
  have he := ((hm.comp (tendsto_rpow_atTop ha')).sub hm).const_add (log A)
  rw [sub_zero,add_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 1] with L hL
  have hl := zero_lt_one.trans hL
  have hh : L ≤ L^A := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL.le ha
  rw [sum_sdiff_eq_sub (primes_mono hh),prime_sum_eq,prime_sum_eq,log_rpow hl,
    log_mul ha'.ne' (log_pos hL).ne']
  dsimp
  ring

end RoughPair

end
end AffineElliott
end
