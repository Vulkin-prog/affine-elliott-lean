module

public import AffineElliott.PrimeWaveError
public import AffineElliott.Divergence

/-! # Uniform near orthogonality against a fixed prime phase -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
namespace Bias
variable {q : ℕ} {ρ A X Y t : ℝ}

def edge (X : ℝ) := (log X)^10

theorem edge_tendsto : Tendsto edge atTop atTop :=
  (tendsto_pow_atTop (by decide : 10 ≠ 0)).comp tendsto_log_atTop

theorem ample (hA : 0 ≤ A) :
    ∀ᶠ X : ℝ in atTop, 2 ≤ ⌊edge X⌋₊ ∧ 4*expense A X / √(⌊edge X⌋₊:ℝ) ≤ 1 := by
  let C := 4 * (4 + 144000 * (2*A+7)^3)
  have hC : 0 < C := by unfold C; positivity
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 2,
    tendsto_log_atTop.eventually_ge_atTop (2*C),edge_tendsto.eventually_ge_atTop 2]
    with X hl hll he
  have hL : 0 < log X := by linarith
  have hn : 2 ≤ ⌊edge X⌋₊ := Nat.le_floor (by simpa)
  refine ⟨hn,?_⟩
  have hu : 4*expense A X ≤ C*(log X)^3 := by
    have hm : 1 ≤ (log X)^3 := one_le_pow₀ (by linarith)
    unfold C expense
    linarith
  have hm : 2 * (C * (log X)^3) ≤ (log X)^5 := by
    calc
      _ ≤ log X*(log X)^3 := by rw [← mul_assoc]; gcongr
      _ = (log X)^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have hx : (1:ℝ) ≤ ⌊edge X⌋₊ := by exact_mod_cast (show 1 ≤ ⌊edge X⌋₊ by omega)
  rw [div_le_iff₀ (by positivity),one_mul]
  refine hu.trans (Real.le_sqrt_of_sq_le ?_)
  have hh := pow_le_pow_left₀ (by positivity) hm 2
  rw [← pow_mul,show 5*2=10 from rfl] at hh
  have hf := Nat.lt_floor_add_one (edge X)
  unfold edge at *
  nlinarith [sq_nonneg (C * log X ^ 3)]

theorem prime_diff (h : X ≤ Y) (f : ℕ → ℂ) :
    ∑ p ∈ primes Y, f p - ∑ p ∈ primes X, f p =
      ∑ p ∈ Icc (⌊X⌋₊+1) ⌊Y⌋₊ with p.Prime, f p := by
  have he : primes Y \ primes X = (Icc (⌊X⌋₊+1) ⌊Y⌋₊).filter Nat.Prime := by
    ext p
    simp only [primes,mem_filter,mem_Icc]
    by_cases hp : p.Prime <;> simp [hp]
    omega
  rw [← sum_sdiff_eq_sub (primes_mono h),he]

def integral (f : ℕ → ℂ) (Y : ℝ) := ∑ p ∈ primes Y, f p / p

theorem prime_mass_edge [NeZero q] (χ : DirichletCharacter ℂ q)
    (t X : ℝ) : ‖integral (twist χ t) X‖ ≤ ∑ p ∈ primes X, 1/(p:ℝ) := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  rw [norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (twist_norm _ _ (mem_filter.mp hp).2.pos) (by positivity)

theorem prime_wave (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 0 ≤ A) (hρ : 0 < ρ) :
    ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X^A →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X^A → (χ ≠ 1 ∨ ρ ≤ |t|) →
      ∀ Y : ℝ, 0 ≤ Y → Y ≤ X →
      ‖integral (twist χ t) Y‖ ≤
        (∑ p ∈ primes (edge X), 1/(p:ℝ)) + 1 + 2*(1+2/ρ) := by
  filter_upwards [ample hA,eventually_ge_atTop 2] with X ha hx q _ hq χ t ht hu Y hy hy'
  have hb : 0 ≤ 2*(1+2/ρ) := by positivity
  rcases le_total Y (edge X) with h|h
  · have hh := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℝ))
      (primes_mono h) (fun _ _ _ => by positivity)
    exact (prime_mass_edge χ t Y).trans (by linarith)
  let a := ⌊edge X⌋₊
  let b := ⌊Y⌋₊
  let z : ℂ := if χ = 1 then 1 else 0
  have he := full_error hGRH hA hx ha.1 ((Nat.floor_le hy).trans hy') χ hq ht
  rw [error_identity χ t ha.1] at he
  have he' : ‖integral (twist χ t) Y - integral (twist χ t) (edge X) -
      z * ∑ n ∈ Icc (a+1) b, weightedCell t n‖ ≤ 1 := by
    unfold integral
    rw [prime_diff h]
    exact he.trans ha.2
  have hz : ‖z * ∑ n ∈ Icc (a+1) b, weightedCell t n‖ ≤ 2*(1+2/ρ) := by
    by_cases hc : χ = 1
    · rw [show z = 1 by simp [z,hc],one_mul]
      exact pole_bound ha.1 (Nat.floor_mono h) hρ (hu.resolve_left (not_not.mpr hc))
    · simpa [z,hc] using hb
  have hm := (norm_le_norm_sub_add _ _).trans (add_le_add he' hz)
  have hl := prime_mass_edge χ t (edge X)
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hm hl).trans (by linarith))


/-- The low primes and a fixed error contribute less than every
positive multiple of the square root of the total prime mass. -/
theorem edge_small {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∀ᶠ X : ℝ in atTop, (∑ p ∈ primes (edge X), 1/(p:ℝ)) + B ≤ ε*√(log (log X)) := by
  obtain ⟨C,h⟩ := prefix_mertens
  have hg := (Real.tendsto_sqrt_atTop.comp loglog_grows).eventually
    (loglog_little (half_pos hε) ((log 10 + C + B)/2))
  filter_upwards [hg, edge_tendsto.eventually_ge_atTop 2,
    tendsto_log_atTop.eventually_gt_atTop 0,loglog_grows.eventually_gt_atTop 0]
    with X hx he hl hr
  change log √(log (log X)) + (log 10 + C + B)/2 < ε/2 * √(log (log X)) at hx
  have hp := (abs_le.mp (h _ he)).2
  have hlog : log (log (edge X)) = log 10 + log (log (log X)) := by
    rw [edge,log_pow]
    norm_num
    exact log_mul (by norm_num) hr.ne'
  rw [hlog] at hp
  rw [Real.log_sqrt (by positivity)] at hx
  linarith

theorem off_twist (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 0 ≤ A) (hρ : 0 < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X^A →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X^A → (χ ≠ 1 ∨ ρ ≤ |t|) →
      ∀ Y : ℝ, 0 ≤ Y → Y ≤ X → ‖integral (twist χ t) Y‖ ≤ ε*√(log (log X)) := by
  filter_upwards [prime_wave hGRH hA hρ,edge_small hε (1+2*(1+2/ρ))]
    with X hm hl q _ hq χ t ht hu Y hy hy'
  exact (hm q hq χ t ht hu Y hy hy').trans (by rwa [add_assoc])

end Bias

end
end AffineElliott
end
