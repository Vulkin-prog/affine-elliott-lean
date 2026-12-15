module

public import AffineElliott.Model

/-! # Finite uniform expectations and independent coordinate products -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {ι κ : Type*} [Fintype ι]

def finiteAvg (f : ι → ℂ) := (∑ i, f i) / Fintype.card ι

theorem finiteAvg_const [Nonempty ι] (z : ℂ) : finiteAvg (fun _ : ι => z) = z := by
  have h : (Fintype.card ι:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [finiteAvg,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ h]

theorem finiteAvg_congr {f g : ι → ℂ} (he : ∀ i, f i = g i) : finiteAvg f = finiteAvg g :=
  congrArg finiteAvg (funext he)

theorem finiteAvg_mul (f : ι → ℂ) (z : ℂ) : finiteAvg (fun i => f i * z) = finiteAvg f * z := by
  rw [finiteAvg,← sum_mul,finiteAvg,div_mul_eq_mul_div]

theorem mul_finiteAvg (z : ℂ) (f : ι → ℂ) : finiteAvg (fun i => z * f i) = z * finiteAvg f := by
  rw [finiteAvg,← mul_sum,finiteAvg,mul_div_assoc]

theorem finiteAvg_div (f : ι → ℂ) (z : ℂ) : finiteAvg (fun i => f i / z) = finiteAvg f / z := by
  simp only [div_eq_mul_inv,finiteAvg_mul]

theorem finiteAvg_sub (f g : ι → ℂ) : finiteAvg (fun i => f i - g i) = finiteAvg f - finiteAvg g := by
  rw [finiteAvg,sum_sub_distrib,finiteAvg,finiteAvg,sub_div]

theorem finiteAvg_sum {J : Finset κ} (f : ι → κ → ℂ) :
    finiteAvg (fun i => ∑ j ∈ J, f i j) = ∑ j ∈ J, finiteAvg (fun i => f i j) := by
  simp only [finiteAvg,div_eq_mul_inv,sum_mul]
  rw [sum_comm]

theorem finiteAvg_product [DecidableEq ι] [Fintype κ] (g : ι → κ → ℂ) :
    finiteAvg (fun σ : ι → κ => ∏ i, g i (σ i)) = ∏ i, finiteAvg (g i) := by
  simp only [finiteAvg,← Fintype.prod_sum,Fintype.card_fun,Nat.cast_pow,prod_div_distrib,
    prod_const,card_univ]

theorem finiteAvg_bound [Nonempty ι] {f : ι → ℂ} {R : ℝ}
    (h : ∀ i, ‖f i‖ ≤ R) : ‖finiteAvg f‖ ≤ R := by
  rw [finiteAvg,norm_div,Complex.norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ R (fun _ _ => h _)).trans_eq
    (by rw [card_univ,nsmul_eq_mul,mul_comm]))

theorem finiteAvg_large [Nonempty ι] (f : ι → ℂ) : ∃ i, ‖finiteAvg f‖ ≤ ‖f i‖ := by
  obtain ⟨i,_,h⟩ := exists_max_image univ (fun i => ‖f i‖) univ_nonempty
  exact ⟨i,finiteAvg_bound fun j => h j (mem_univ j)⟩

end
end AffineElliott
end
