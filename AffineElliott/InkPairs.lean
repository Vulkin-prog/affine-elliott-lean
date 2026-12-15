module

public import AffineElliott.Ink

/-! # Exact mixed moments for disjoint sign queries -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {P : Type*} [Fintype P] [DecidableEq P]

theorem ink_independent (ρ : ℝ) (f : P → ℂ) {B C : Finset P} (hBC : Disjoint B C) :
    (∑ σ, (inkWeight ρ f σ:ℂ) * (inkRead B σ * conj (inkRead C σ))) =
      (∑ σ, (inkWeight ρ f σ:ℂ) * inkRead B σ) *
        conj (∑ σ, (inkWeight ρ f σ:ℂ) * inkRead C σ) := by
  let h := fun (B : Finset P) (p : P) (b : Fin 4) => if p ∈ B then ink b else (1:ℂ)
  let g := fun (p : P) (b : Fin 4) => conj (h C p b)
  have hh (A : Finset P) (σ : P → Fin 4) : inkRead A σ = ∏ p, h A p (σ p) := by
    simp [h,prod_ite_mem,inkRead]
  have hg (σ : P → Fin 4) : conj (inkRead C σ) = ∏ p, g p (σ p) := by
    rw [hh,map_prod]
  rw [map_sum]
  simp only [map_mul,Complex.conj_ofReal,hg,hh B,← prod_mul_distrib]
  rw [ink_factor ρ f (fun p b => h B p b * g p b),ink_factor ρ f (h B),
    ink_factor ρ f g,← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  have hl : ∑ b, (inkLaw ρ (f p) b:ℂ) = 1 := by
    rw [← Complex.ofReal_sum,inkLaw_sum,Complex.ofReal_one]
  by_cases hp : p ∈ B
  · have he : ∀ b, g p b = 1 := fun b => by
      simp [g,h,Finset.disjoint_left.mp hBC hp]
    simp only [he,mul_one,hl]
  · have he : ∀ b, h B p b = 1 := fun b => by simp [h,hp]
    simp only [he,mul_one,one_mul,hl]

theorem ink_read_pair {ρ : ℝ} (hρ : 0 ≤ ρ) {f : P → ℂ} (hf : ∀ p, ‖f p‖ ≤ 1)
    {B C : Finset P} (hBC : Disjoint B C) :
    ‖∑ σ, (inkWeight ρ f σ:ℂ) * (inkRead B σ * conj (inkRead C σ))‖ ≤
      ρ^B.card * ρ^C.card := by
  rw [ink_independent ρ f hBC,ink_read_average,ink_read_average,norm_mul,RCLike.norm_conj]
  have h (D : Finset P) : ‖(ρ:ℂ)^D.card * ∏ p ∈ D, f p‖ ≤ ρ^D.card := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hρ,norm_prod]
    exact mul_le_of_le_one_right (by positivity)
      (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => hf p))
  exact mul_le_mul (h B) (h C) (norm_nonneg _) (by positivity)

theorem ink_diagonal (ρ : ℝ) (f : P → ℂ) (B : Finset P) :
    (∑ σ, (inkWeight ρ f σ:ℂ) * (inkRead B σ * conj (inkRead B σ))) = 1 := by
  simp only [Complex.mul_conj',inkRead_norm,Complex.ofReal_one,one_pow,mul_one,
    ← Complex.ofReal_sum,inkWeight_sum]

/-- The weighted squared norm is a sum of cross terms. -/
theorem weighted_sq_expansion {Ω D : Type*} [Fintype Ω] (w : Ω → ℝ) (A : Finset D)
    (a : D → ℂ) (r : D → Ω → ℂ) :
    (∑ σ, w σ * ‖∑ d ∈ A, a d * r d σ‖^2) =
      ∑ d ∈ A, ∑ e ∈ A, (a d * conj (a e) *
        ∑ σ, (w σ:ℂ) * (r d σ * conj (r e σ))).re := by
  have he (z : ℂ) : ‖z‖^2 = (z * conj z).re := by
    rw [Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]
  simp_rw [he,map_sum,map_mul,sum_mul_sum,Complex.re_sum,mul_sum,Complex.re_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  refine sum_congr rfl (fun e _ => sum_congr rfl (fun σ _ => ?_))
  rw [← Complex.re_ofReal_mul]
  congr 1
  ring

end
end AffineElliott
end
