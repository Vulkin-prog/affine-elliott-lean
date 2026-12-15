module

public import AffineElliott.SliceDensity
public import AffineElliott.PeakEstimate
public import Chowla.Rows.Band
public import Chowla.Sieve.PrimeCount

/-! # First and second moments of the shifted prime weights -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LimitLaw
open MeasureTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {T : Slice Ω} {A B : Set ℚ} {U V : Set Ω} {q : ℚ} {k : ℕ}
  {j : Fin k → ℚ} {c : Fin k → Bool} {f : Ω → ℂ}
open ErdosGRH
open Chowla (Signal)
variable {X : ℕ → ℝ} {s : ℕ → Signal} {d : ℕ → ℕ → ℂ}
open Chowla.Entropy.Haar
open Chowla.Rows (top top_nonneg top_density top_second)
open Chowla.Law (mem_primes)
variable {P : ℕ}

def bandMod (P : ℕ) := ∏ p ∈ Chowla.Law.primes P, p

theorem bandMod_pos (P : ℕ) : 0 < bandMod P :=
  Finset.prod_pos fun _ hp => (mem_primes.mp hp).2.pos

instance (P : ℕ) : NeZero (bandMod P) := ⟨(bandMod_pos P).ne'⟩

theorem divides_band (p : ℕ) (hp : p ∈ Chowla.Law.primes P) : p ∣ bandMod P :=
  dvd_prod_of_mem id hp

/-- Read the single residue modulo the product of the primes in the band.
The integer representative can be shifted directly inside each divisor test. -/
def weight (T : Slice Ω) (P v : ℕ) (y : Ω) :=
  top P (T.res (bandMod P-1) y + v)

theorem weight_eq (T : Slice Ω) (P v : ℕ) (y : Ω) : weight T P v y =
    (∑ p ∈ (Ico P (2*P)).filter Nat.Prime,
      if p ∣ T.res (bandMod P-1) y + v then (p:ℝ) else 0) / (Chowla.Law.primes P).card :=
  expect_eq_sum_div_card (Chowla.Law.primes P) (fun p => Chowla.Erase.mark p (T.res (bandMod P-1) y + v))

theorem weight_measurable (T : Slice Ω) (P v : ℕ) :
    Measurable[field T ∅] (weight T P v) :=
  (measurable_of_countable (fun x => top P (x+v))).comp (visible_res T ∅ _)

theorem prime_means (hne : (Chowla.Law.primes P).Nonempty)
    (hp : (P:ℝ) ≤ 8 * log P * (Chowla.Law.primes P).card) (v : ℕ) :
    mean (bandMod P) (fun x => top P (x+v)) = 1 ∧
    mean (bandMod P) (fun x => (top P (x+v))^2) ≤ 1 + 16*log P := by
  have h := top_density hne (M:=bandMod P) divides_band
  have hm : (0:ℝ) < (Chowla.Law.primes P).card := by exact_mod_cast card_pos.mpr hne
  refine ⟨(mean_shift (bandMod P) h.depends v).trans h.integral,?_⟩
  have he : Depends (bandMod P) (fun x => top P x ^ 2) :=
    h.depends.map (fun a => a^2)
  rw [mean_shift (bandMod P) he]
  refine (top_second hne divides_band).trans (add_le_add le_rfl ?_)
  rw [div_le_iff₀ hm]
  linarith

variable [IsFiniteMeasure μ]

theorem prime_estimates (h : IsLimit μ T X s d) (hx : Tendsto X atTop atTop)
    (hr : 2*T.hi ≤ 5*T.lo) (hne : (Chowla.Law.primes P).Nonempty)
    (hp : (P:ℝ) ≤ 8 * log P * (Chowla.Law.primes P).card) :
    Estimates μ T P (weight T P) := by
  have h₁ (v : ℕ) := h.compare hx hr (bandMod P) (F:=fun x => top P (x+v))
    (fun _ => top_nonneg ..)
  have h₂ (v : ℕ) := h.compare hx hr (bandMod P) (F:=fun x => (top P (x+v))^2)
    (fun _ => sq_nonneg _)
  refine ⟨weight_measurable T P,fun v y => top_nonneg ..,h.mass hx hr,
    integrable_finsetSum _ (fun v _ => (h₁ v).1),
    integrable_finsetSum _ (fun v _ => (h₂ v).1),?_,?_⟩
  · unfold total weight
    rw [integral_finsetSum _ (fun v _ => (h₁ v).1)]
    calc
      _ ≤ ∑ _v ∈ range P, (3:ℝ) := sum_le_sum fun v _ =>
        (h₁ v).2.trans_eq (by rw [(prime_means hne hp v).1,mul_one])
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
  · unfold energy weight
    rw [integral_finsetSum _ (fun v _ => (h₂ v).1)]
    calc
      _ ≤ ∑ _v ∈ range P, 3*(1 + 16*log P) := sum_le_sum fun v _ =>
        (h₂ v).2.trans (mul_le_mul_of_nonneg_left (prime_means hne hp v).2 (by norm_num))
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

end LimitLaw

end
end AffineElliott
end
