module

public import AffineElliott.PrimeWaveBound

/-! # An energy bound for disjoint intervals of primes -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Bias
variable {q b : ℕ} {X Y Z s t : ℝ} {f : ℕ → ℂ}
  {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ b}

/-- Complex prime correlation. The modulus is taken after summing and
the bias may point in a different direction at every cutoff. -/
def value (f g : ℕ → ℂ) (X : ℝ) := integral (fun p => f p * conj (g p)) X

def residual (f g h : ℕ → ℂ) (X : ℝ) := value f h X - value g h X

theorem twist_value [NeZero q] [NeZero b] (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ b) (s t X : ℝ) :
    value (twist ψ t) (twist χ s) X = integral (twist (quotientChar ψ χ) (t-s)) X := by
  unfold value integral
  refine sum_congr rfl fun p hp => ?_
  rw [twist_quotient_all ψ χ t s (mem_filter.mp hp).2.pos]

theorem residual_eq (f g h : ℕ → ℂ) (X : ℝ) :
    residual f g h X = ∑ p ∈ primes X, (f p - g p) * conj (h p) / p := by
  simp only [residual,value,integral,← sum_sub_distrib,sub_mul,sub_div]

theorem disk_cost {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖u-v‖^2 ≤ 2*(1-(u*conj v).re) := by
  have h (z : ℂ) (hz : ‖z‖ ≤ 1) : z.re*z.re + z.im*z.im ≤ 1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm]
    exact pow_le_one₀ (norm_nonneg _) hz
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  linarith only [h u hu,h v hv]

theorem nonnegative (hf : MultiplicativeDisk f) (χ : DirichletCharacter ℂ q) (t X : ℝ) :
    0 ≤ distSq f (twist χ t) X :=
  sum_nonneg fun p hp => div_nonneg (summand_budget hf χ t (mem_filter.mp hp).2).1 (by positivity)

theorem log_upper : ∀ᶠ X : ℝ in atTop, (∑ p ∈ primes X, 1/(p:ℝ)) ≤ 2*log (log X) := by
  obtain ⟨C,h⟩ := prefix_mertens
  filter_upwards [loglog_grows.eventually_ge_atTop C,eventually_ge_atTop 2] with X hx hl
  linarith [(abs_le.mp (h X hl)).2]

theorem energy (hf : MultiplicativeDisk f) {g h : ℕ → ℂ}
    (hg : MultiplicativeDisk g) (hh : MultiplicativeDisk h) (hy : Y ≤ X) :
    ‖residual f g h X - residual f g h Y‖^2 ≤
      2 * (distSq f g X - distSq f g Y) * ∑ p ∈ primes X, 1/(p:ℝ) := by
  let S := primes X \ primes Y
  have hp {p : ℕ} (he : p ∈ S) : p.Prime := (mem_filter.mp (mem_sdiff.mp he).1).2
  have hn : ∀ p ∈ S, 0 ≤ 2 * charge f g p := by
    intro p h
    have e := disk_cost (hf.2.1 p (hp h).pos) (hg.2.1 p (hp h).pos)
    exact mul_nonneg (by norm_num) (div_nonneg (by linarith [sq_nonneg (‖f p-g p‖)])
      (Nat.cast_nonneg p))
  rw [residual_eq,residual_eq,← sum_sdiff_eq_sub (primes_mono hy)]
  change _ ≤ 2 * ((∑ p ∈ primes X, charge f g p) - ∑ p ∈ primes Y, charge f g p) * _
  rw [← sum_sdiff_eq_sub (primes_mono hy),mul_sum _ _ (2:ℝ)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have hm := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℝ))
    (show S ⊆ primes X from sdiff_subset) (fun _ _ _ => by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (sum_nonneg hn))
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul S hn (fun _ _ => by positivity) ?_
  intro p he
  rw [norm_div,Complex.norm_natCast,div_pow,norm_mul,Complex.norm_conj]
  have h₀ := (hp he).pos
  have hl := mul_le_of_le_one_right (norm_nonneg (f p-g p)) (hh.2.1 p h₀)
  have hi := (pow_le_pow_left₀ (by positivity) hl 2).trans
    (disk_cost (hf.2.1 p h₀) (hg.2.1 p h₀))
  exact (div_le_div_of_nonneg_right hi (sq_nonneg (p:ℝ))).trans_eq (by unfold charge; ring)

theorem energy_upper (hf : MultiplicativeDisk f) {g h : ℕ → ℂ}
    (hg : MultiplicativeDisk g) (hh : MultiplicativeDisk h)
    (hx : 0 ≤ X) (hm : (∑ p ∈ primes X, 1/(p:ℝ)) ≤ 2*log (log X)) (hd : 0 ≤ distSq f g X) :
    ‖residual f g h X‖^2 ≤ 4 * distSq f g X * log (log X) := by
  have he := energy hf hg hh hx
  have h₀ : primes 0 = ∅ := by simp [primes,show ¬Nat.Prime 0 from Nat.not_prime_zero]
  rw [residual_eq f g h 0, h₀,sum_empty,sub_zero,show distSq f g 0 = 0 by
    simp only [distSq,h₀,sum_empty],sub_zero] at he
  exact he.trans ((mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * distSq f g X)).trans_eq
    (by ring))

end Bias

end
end AffineElliott
end
