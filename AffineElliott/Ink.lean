module

public import AffineElliott.Model

/-! # A four-letter randomization with an exact complex first moment -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- Four possible signs at a letter position. -/
def ink : Fin 4 → ℂ := ![1,-1,Complex.I,-Complex.I]

theorem ink_norm (b : Fin 4) : ‖ink b‖ = 1 := by
  fin_cases b <;> simp [ink]

/-- Tilt of the uniform law towards the disk value z. -/
def inkLaw (ρ : ℝ) (z : ℂ) (b : Fin 4) : ℝ :=
  (1 + 2 * ρ * (z * conj (ink b)).re) / 4

theorem inkLaw_pos {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : ρ ≤ 1/4)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (b : Fin 4) : 0 < inkLaw ρ z b := by
  have h := Complex.abs_re_le_norm (z * conj (ink b))
  rw [norm_mul,RCLike.norm_conj,ink_norm,mul_one] at h
  have he := (abs_le.mp (h.trans hz)).1
  unfold inkLaw
  nlinarith

theorem inkLaw_sum (ρ : ℝ) (z : ℂ) : ∑ b, inkLaw ρ z b = 1 := by
  simp [Fin.sum_univ_succ,inkLaw,ink,Complex.mul_re]
  ring

theorem inkLaw_mean (ρ : ℝ) (z : ℂ) :
    ∑ b, (inkLaw ρ z b:ℂ) * ink b = (ρ:ℂ) * z := by
  apply Complex.ext <;>
    simp [Fin.sum_univ_succ,inkLaw,ink,Complex.mul_re,Complex.mul_im] <;> ring

theorem inkLaw_cost {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : ρ ≤ 1/4)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (b : Fin 4) :
    log (inkLaw ρ z b / inkLaw 0 z b) ≤ 2*ρ*‖z‖ := by
  have h := (Complex.re_le_norm (z * conj (ink b)))
  rw [norm_mul,RCLike.norm_conj,ink_norm,mul_one] at h
  have h0 : 0 < inkLaw 0 z b := by simp [inkLaw]
  apply (log_le_sub_one_of_pos (div_pos (inkLaw_pos hρ hu hz b) h0)).trans
  simp only [inkLaw,mul_zero,zero_mul,add_zero,div_div_eq_mul_div,div_one]
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*ρ by positivity)]

/-- Joint probability of the finite sign vector. -/
def inkWeight {P : Type*} [Fintype P] (ρ : ℝ) (f : P → ℂ) (σ : P → Fin 4) :=
  ∏ p, inkLaw ρ (f p) (σ p)

variable {P : Type*} [Fintype P]

theorem inkWeight_pos {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : ρ ≤ 1/4)
    {f : P → ℂ} (hf : ∀ p, ‖f p‖ ≤ 1) (σ : P → Fin 4) : 0 < inkWeight ρ f σ :=
  prod_pos fun p _ => inkLaw_pos hρ hu (hf p) _

theorem inkWeight_sum [DecidableEq P] (ρ : ℝ) (f : P → ℂ) :
    ∑ σ, inkWeight ρ f σ = 1 := by
  unfold inkWeight
  rw [← Fintype.prod_sum]
  simp [inkLaw_sum]

/-- The reference distribution does not read any letter values. -/
theorem inkWeight_zero (f : P → ℂ) : inkWeight 0 f = inkWeight 0 (fun _ : P => 0) := by
  ext σ
  simp [inkWeight,inkLaw]

theorem inkWeight_cost {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : ρ ≤ 1/4)
    {f : P → ℂ} (hf : ∀ p, ‖f p‖ ≤ 1) (σ : P → Fin 4) :
    log (inkWeight ρ f σ / inkWeight 0 f σ) ≤ 2*ρ * ∑ p, ‖f p‖ := by
  have he (p : P) : inkLaw ρ (f p) (σ p) / inkLaw 0 (f p) (σ p) ≠ 0 :=
    (div_pos (inkLaw_pos hρ hu (hf p) _) (by simp [inkLaw])).ne'
  unfold inkWeight
  rw [← prod_div_distrib,log_prod (fun p _ => he p),mul_sum]
  exact sum_le_sum fun p _ => inkLaw_cost hρ hu (hf p) _

theorem ink_factor [DecidableEq P] (ρ : ℝ) (f : P → ℂ) (h : P → Fin 4 → ℂ) :
    (∑ σ, (inkWeight ρ f σ:ℂ) * ∏ p, h p (σ p)) =
      ∏ p, ∑ b, (inkLaw ρ (f p) b:ℂ) * h p b := by
  simp only [inkWeight,Complex.ofReal_prod,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun p b => (inkLaw ρ (f p) b:ℂ) * h p b)).symm

/-- Product of the signed readings over one query, including an empty query. -/
def inkRead (B : Finset P) (σ : P → Fin 4) := ∏ p ∈ B, ink (σ p)

omit [Fintype P] in
theorem inkRead_norm (B : Finset P) (σ : P → Fin 4) : ‖inkRead B σ‖ = 1 := by
  simp [inkRead,norm_prod,ink_norm]

theorem ink_read_average [DecidableEq P] (ρ : ℝ) (f : P → ℂ) (B : Finset P) :
    (∑ σ, (inkWeight ρ f σ:ℂ) * inkRead B σ) =
      (ρ:ℂ)^B.card * ∏ p ∈ B, f p := by
  let h := fun (p : P) (b : Fin 4) => if p ∈ B then ink b else (1:ℂ)
  have hh (σ : P → Fin 4) : (∏ p, h p (σ p)) = inkRead B σ := by
    simp [h,prod_ite_mem,inkRead]
  simp_rw [← hh]
  rw [ink_factor ρ f h,← prod_const,← prod_mul_distrib]
  conv_rhs => rw [← univ_inter B,← prod_ite_mem]
  apply prod_congr rfl
  intro p _
  by_cases hp : p ∈ B
  · simp [h,hp,inkLaw_mean]
  · simp only [h,hp,ite_false,mul_one,← Complex.ofReal_sum,inkLaw_sum,Complex.ofReal_one]

end
end AffineElliott
end
