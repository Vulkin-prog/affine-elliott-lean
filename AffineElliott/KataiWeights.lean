module

public import AffineElliott.PrimeProgression

/-! # Insertion of prime divisors and control of repeated factors in Kátai's criterion -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


theorem disk_weight_mul {x y : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) (h : y ≤ 1) :
    x*y ≤ 1 := (mul_le_of_le_one_left hy hx).trans h

/-- One multiplier per prime. No relation is required at repeated factors. -/
def PrimeRule (D : ℕ → ℂ) (p : ℕ) : Prop :=
  ∃ ω : ℂ, ‖ω‖ ≤ 1 ∧ ∀ n : ℕ, 0 < n → ¬ p ∣ n → D (p*n) = ω * D n

def FixedPrimeRule (D : ℕ → ℕ → ℂ) : Prop :=
  (∀ i n, 0 < n → ‖D i n‖ ≤ 1) ∧ ∀ p : ℕ, p.Prime → ∀ᶠ i in atTop, PrimeRule (D i) p

namespace Katai
variable {A : Finset ℕ} {N p : ℕ} {D b : ℕ → ℂ} {ω : ℂ}

theorem count_slice (N : ℕ) (hp : 0 < p) :
    (∑ n ∈ Ioc 0 N, if p ∣ n then (1:ℝ) else 0) ≤ (N:ℝ) * (p:ℝ)⁻¹ := by
  rw [← div_eq_mul_inv,(show (∑ n ∈ Ioc 0 N, if p ∣ n then (1:ℝ) else 0) = ((N / p:ℕ):ℝ) by
      rw [← Chowla.Swap.sum_dvd]
      apply sum_bij' (fun n _ => n-1) (fun i _ => i+1)
      all_goals intros; simp_all only [mem_range,mem_Ioc]
      all_goals first | omega | rw [Nat.sub_add_cancel (by omega)])]
  exact (le_div_iff₀ (by positivity : (0:ℝ) < p)).mpr (by exact_mod_cast Nat.div_mul_le_self N p)

theorem variance (hA : ∀ p ∈ A, p.Prime) (hm : 0 < divMass A) :
    ∀ᶠ N : ℕ in atTop,
      ∑ n ∈ Ioc 0 N, (multiplicityAt A n - divMass A)^2 ≤ 2*divMass A*N := by
  let f := fun n : ℕ => (multiplicityAt A n - divMass A)^2
  have hf : Chowla.Law.Bdd (fun _ n => f n) := Chowla.Divisors.bdd_sq_w A (fun n => n)
  have hi (u : Chowla.Law.Cut) : Chowla.Law.I u 1 (fun _ n => f n) ≤ divMass A := by
    have hv := Chowla.Swap.I_prime_variance_le u 1 A hA
    rw [Nat.cast_one,one_mul] at hv
    simp only [f,multiplicity_sum]
    exact hv
  simpa only [one_mul] using raw_to_budget (b:=1) (f:=f) hf hm hi

theorem insert_weight (hD : ∀ n, 0 < n → ‖D n‖ ≤ 1) (hb : ∀ n, 0 < n → ‖b n‖ ≤ 1)
    (hv : ∑ n ∈ Ioc 0 N, (multiplicityAt A n - divMass A)^2 ≤ 2*divMass A*N) :
    ‖(∑ n ∈ Ioc 0 N, (multiplicityAt A n:ℂ) * (D n * b n)) -
      (divMass A:ℂ) * ∑ n ∈ Ioc 0 N, D n * b n‖ ≤ √(2*divMass A) * N := by
  rw [mul_sum,← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  refine le_trans (b:=∑ n ∈ Ioc 0 N, |multiplicityAt A n - divMass A|) ?_ ?_
  · refine sum_le_sum fun n hn => ?_
    have hn' := (mem_Ioc.mp hn).1
    rw [← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,norm_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (disk_weight_mul (hD n hn') (norm_nonneg _) (hb n hn'))
  have h := sum_mul_sq_le_sq_mul_sq (Ioc 0 N) (fun _ => (1:ℝ))
    (fun n => |multiplicityAt A n - divMass A|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc,Nat.sub_zero,sq_abs] at h
  have hm : 0 ≤ divMass A := Chowla.Divisors.mass_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact h.trans ((mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)).trans (le_of_eq (by ring)))

theorem dilation_sum (hp : 0 < p) (hz : ∀ n, N < n → b n = 0) :
    (∑ n ∈ Ioc 0 N, if p ∣ n then D n * b n else 0) =
    ∑ u ∈ Ioc 0 N, D (p*u) * b (p*u) := by
  rw [← sum_filter]
  symm
  rw [← sum_subset (show Ioc 0 (N/p) ⊆ Ioc 0 N from
    Ioc_subset_Ioc le_rfl (Nat.div_le_self ..)) (fun n hn he => by
      have h : ¬ n ≤ N/p := fun h => he (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,h⟩)
      rw [hz _ (by rw [Nat.le_div_iff_mul_le hp,mul_comm] at h; omega),mul_zero])]
  apply sum_bij' (fun u _ => p*u) (fun n _ => n/p)
  · intro u hu
    obtain ⟨hu,hu'⟩ := mem_Ioc.mp hu
    rw [Nat.le_div_iff_mul_le hp,mul_comm] at hu'
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp hu,hu'⟩,dvd_mul_right ..⟩
  · intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hd) hp,Nat.div_le_div_right h₂⟩
  · exact fun u _ => Nat.mul_div_cancel_left _ hp
  · exact fun n hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intros; rfl

theorem repeated (hp : 0 < p) (hD : ∀ n, 0 < n → ‖D n‖ ≤ 1)
    (hb : ∀ n, 0 < n → ‖b n‖ ≤ 1) (hz : ∀ n, N < n → b n = 0)
    (hw : ‖ω‖ ≤ 1) (he : ∀ n : ℕ, 0 < n → ¬ p ∣ n → D (p*n) = ω * D n) :
    ‖(∑ u ∈ Ioc 0 N, D (p*u)*b (p*u)) -
      ∑ u ∈ Ioc 0 N, D u * (ω * b (p*u))‖ ≤ 2 * (N:ℝ) * (p:ℝ)⁻¹ * (p:ℝ)⁻¹ := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  let F := fun u => if p ∣ u then (1:ℝ) else 0
  rw [← sum_subset (show Ioc 0 (N/p) ⊆ Ioc 0 N from
    Ioc_subset_Ioc le_rfl (Nat.div_le_self ..)) (fun n hn e => by
      have h : ¬ n ≤ N/p := fun h => e (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,h⟩)
      rw [Nat.le_div_iff_mul_le hp,mul_comm] at h
      simp [hz _ (Nat.lt_of_not_ge h)])]
  calc
    _ ≤ ∑ u ∈ Ioc 0 (N/p), 2 * F u := by
      refine sum_le_sum fun u hu => ?_
      have h := (mem_Ioc.mp hu).1
      have h' := Nat.mul_pos hp h
      by_cases e : p ∣ u
      · simp only [F,e,ite_true,mul_one]
        refine (norm_sub_le ..).trans ?_
        rw [norm_mul,norm_mul,norm_mul]
        have hh := disk_weight_mul hw (norm_nonneg _) (hb _ h')
        linarith [disk_weight_mul (hD _ h') (norm_nonneg _) (hb _ h'),
          disk_weight_mul (hD _ h) (by positivity) hh]
      · simp [F,e,he u h e,mul_assoc,mul_comm,mul_left_comm]
    _ ≤ _ := by
      rw [← mul_sum]
      have h : ((N/p:ℕ):ℝ) ≤ N * (p:ℝ)⁻¹ := by
        rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : (0:ℝ) < p)]
        exact_mod_cast Nat.div_mul_le_self N p
      have g := (count_slice (N/p) hp).trans (mul_le_mul_of_nonneg_right h (by positivity))
      exact (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring))

end Katai

end
end AffineElliott
end
