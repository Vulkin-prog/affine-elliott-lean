module

public import AffineElliott.PrimeShells
public import AffineElliott.ReciprocalBand

/-! # A single twist controlling all larger prime cutoffs -/
open Real Finset Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott.Frequency
@[expose] public section


variable {f : ℕ → ℂ} {q p : ℕ} {X Z L u : ℝ}

def coeff (f : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (t : ℝ) (p : ℕ) :=
  f p * conj (twist χ t p) / (p:ℂ)

theorem coeff_norm (hf : MultiplicativeDisk f) (χ : DirichletCharacter ℂ q) (t : ℝ)
    (p : ℕ) (hp : p.Prime) : ‖coeff f χ t p‖ ≤ 1/(p:ℝ) := by
  rw [coeff,norm_div,norm_mul,RCLike.norm_conj,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right
    (norm_nonneg _) (twist_norm χ t hp.pos)).trans (hf.2.1 p hp.pos)) (by positivity)

theorem coeff_shift (χ : DirichletCharacter ℂ q) (t L u : ℝ) (hp : p.Prime) :
    coeff f χ (t - u/L) p = coeff f χ t p * wave (freq L p) u := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hp'' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h : conj ((p:ℂ)^(((t-u/L:ℝ):ℂ)*Complex.I)) =
      conj ((p:ℂ)^((t:ℂ)*Complex.I)) * wave (freq L p) u := by
    rw [Complex.cpow_def_of_ne_zero hp'',Complex.cpow_def_of_ne_zero hp'',
      ← Complex.ofReal_natCast,← Complex.ofReal_log hp'.le,← Complex.exp_conj,
      ← Complex.exp_conj,wave,freq,← Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_sub,Complex.ofReal_div,map_mul, map_div₀,map_sub,Complex.conj_ofReal,Complex.conj_I]
    ring
  unfold coeff twist
  rw [map_mul,map_mul,h]
  ring

theorem distance_eq (f : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (t X : ℝ) :
    distSq f (twist χ t) X = (∑ p ∈ primes X, 1/(p:ℝ)) -
      (∑ p ∈ primes X, coeff f χ t p).re := by
  rw [Complex.re_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [coeff,← Complex.ofReal_natCast,Complex.div_ofReal_re,sub_div]

theorem cost_at_base (hf : MultiplicativeDisk f) (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hx : 1 < X) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    distSq f (twist χ (t-u/log X)) X ≤ distSq f (twist χ t) X + 2 := by
  have hl := log_pos hx
  let L := log X
  have hL : 0 < L := hl
  have hstep (p) (hp : p ∈ primes X) :
      ‖coeff f χ (t-u/L) p - coeff f χ t p‖ ≤ (log p / p) / L := by
    have hpr := (mem_filter.mp hp).2
    have hfq : 0 ≤ freq L p :=
      div_nonneg (log_nonneg (by exact_mod_cast hpr.one_le)) hL.le
    have hh : ‖wave (freq L p) u - 1‖ ≤ freq L p := by
      rw [wave_eq]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hfq hu.1)]
      exact mul_le_of_le_one_right hfq hu.2
    rw [coeff_shift χ t L u hpr,←mul_sub_one,norm_mul]
    refine (mul_le_mul (coeff_norm hf χ t p hpr) hh (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [freq]
    ring
  have hsum : ‖(∑ p ∈ primes X, coeff f χ (t-u/L) p) -
      (∑ p ∈ primes X, coeff f χ t p)‖ ≤ 2 := by
    rw [←sum_sub_distrib]
    refine (norm_sum_le ..).trans ((sum_le_sum hstep).trans ?_)
    rw [←sum_div,div_le_iff₀ hL]
    exact log_prime_budget hx.le
  have he := (abs_le.mp ((Complex.abs_re_le_norm _).trans hsum)).1
  rw [Complex.sub_re] at he
  rw [distance_eq,distance_eq]
  unfold L at he
  linarith

/-- A form of Mertens' estimate with an error uniform over all
pairs of sufficiently large endpoints. -/
theorem mass_error {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ Z : ℝ, X ≤ Z →
      |(∑ p ∈ primes Z, 1/(p:ℝ)) - (∑ p ∈ primes X, 1/(p:ℝ)) -
        log (log Z / log X)| ≤ ε := by
  have ht : Tendsto Erdos970.Mertens.E₂p atTop (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp Erdos970.Mertens.E₂p.bound'
  have hε : ∀ᶠ x in atTop, |Erdos970.Mertens.E₂p x| < ε/2 := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp ht (ε/2) (by positivity))
  obtain ⟨A,hA⟩ := eventually_atTop.1 hε
  filter_upwards [eventually_ge_atTop A,eventually_gt_atTop 1] with X hx h1 Z hz
  rw [RoughPair.prime_sum_eq,RoughPair.prime_sum_eq,
    log_div (log_pos (h1.trans_le hz)).ne' (log_pos h1).ne']
  have ha := abs_lt.mp (hA X hx)
  have hb := abs_lt.mp (hA Z (hx.trans hz))
  apply abs_le.mpr
  constructor <;> linarith

/-- A small perturbation, chosen before Z, makes the tail correlation
bounded in modulus for every larger cutoff. No multiplicativity is
needed above X apart from the unit disk bound. -/
theorem tail_shift (hx : 1 < X) (hL : 1 ≤ log X) (hf : MultiplicativeDisk f)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ∃ r : ℝ, |r-t| ≤ 1/log X ∧
      distSq f (twist χ r) X ≤ distSq f (twist χ t) X + 2 ∧
      ∀ Z : ℝ, X ≤ Z →
        ‖∑ p ∈ primes Z \ primes X, coeff f χ r p‖ ≤ 2657 := by
  obtain ⟨u,hu,hb⟩ := band_choice (coeff_norm hf χ t) hL
  rw [exp_log (zero_lt_one.trans hx)] at hb
  refine ⟨t-u/log X,?_,cost_at_base hf χ t hx hu,fun Z hz => ?_⟩
  · rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (div_nonneg hu.1 (log_pos hx).le)]
    exact div_le_div_of_nonneg_right hu.2 (log_pos hx).le
  · refine le_trans (le_of_eq (congrArg norm ?_)) (hb Z hz)
    exact sum_congr rfl fun _ hp => coeff_shift χ t _ _ (mem_filter.mp (Finset.mem_sdiff.mp hp).1).2

/-- A common choice of height works for all Z ≥ X. Its squared distance
grows like the logarithm of the ratio of logarithms, up to an additive
constant. The original fit at X loses at most two. -/
theorem transfer :
    ∀ᶠ X : ℝ in atTop, ∀ f : ℕ → ℂ, MultiplicativeDisk f → ∀ q : ℕ,
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
      ∃ r : ℝ, |r-t| ≤ 1/log X ∧
        distSq f (twist χ r) X ≤ distSq f (twist χ t) X + 2 ∧
        ∀ Z : ℝ, X ≤ Z →
          |distSq f (twist χ r) Z - distSq f (twist χ r) X -
            log (log Z / log X)| ≤ 2658 := by
  filter_upwards [mass_error zero_lt_one,eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hm hx hL f hf q χ t
  obtain ⟨r,hr,hd,hb⟩ := tail_shift hx hL hf χ t
  refine ⟨r,hr,hd,fun Z hz => ?_⟩
  have hc := hb Z hz
  rw [sum_sdiff_eq_sub (primes_mono hz)] at hc
  have ha := abs_le.mp ((Complex.abs_re_le_norm _).trans hc)
  rw [Complex.sub_re] at ha
  rw [distance_eq,distance_eq]
  have hi := abs_le.mp (hm Z hz)
  apply abs_le.mpr
  constructor <;> linarith

end
end AffineElliott.Frequency
end
